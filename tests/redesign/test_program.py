"""Independent executable bytes, including mutated/unsupported encodings."""

import hashlib
import struct
from pathlib import Path

import pytest

from src.polysolver import BABYBEAR as P
from src.redesign.program import InvalidProgram, ProgramTable, decode_rv32im


def elf(words, *, base=0x200000):
    """A minimal ELF32 executable with one file-backed instruction segment."""
    ident = b"\x7fELF\x01\x01\x01" + bytes(9)
    header = struct.pack(
        "<16sHHIIIIIHHHHHH", ident, 2, 243, 1, base, 52, 0, 0, 52, 32, 1, 0, 0, 0
    )
    body = struct.pack(f"<{len(words)}I", *words)
    ph = struct.pack("<8I", 1, 84, base, base, len(body), len(body), 5, 4)
    return header + ph + body


@pytest.mark.parametrize(
    "word,expected",
    [
        (0xFE010113, (512, 8, 8, 0xFFFFE0, 1, 0, 0, 0)),  # addi sp,sp,-32
        (0x00C58533, (512, 40, 44, 48, 1, 1, 0, 0)),  # add a0,a1,a2
        (0x40C58533, (513, 40, 44, 48, 1, 1, 0, 0)),  # sub a0,a1,a2
        (0x01F59513, (517, 40, 44, 31, 1, 0, 0, 0)),  # slli a0,a1,31
        (0x41F5D513, (519, 40, 44, 31, 1, 0, 0, 0)),  # srai a0,a1,31
        (0xFFF58503, (534, 40, 44, 65535, 1, 2, 1, 1)),  # lb a0,-1(a1)
        (0x0005A003, (528, 0, 44, 0, 1, 2, 0, 0)),  # lw zero,0(a1)
        (0xFEA12E23, (531, 40, 8, 65532, 1, 2, 1, 1)),  # sw a0,-4(sp)
        (0xFEB50EE3, (544, 40, 44, P - 4, 1, 1, 0, 0)),  # beq a0,a1,-4
        (0xFFDFF0EF, (560, 4, 0, P - 4, 1, 0, 1, 0)),  # jal ra,-4
        (0x0080006F, (560, 0, 0, 8, 1, 0, 0, 0)),  # jal zero,8
        (0xFFF58567, (565, 40, 44, 65535, 1, 0, 1, 1)),  # jalr a0,-1(a1)
        (0xFFFFF537, (561, 40, 0, 0xFFFFF, 1, 0, 1, 0)),  # lui a0,0xfffff
        (0xFFFFF517, (576, 40, 0, 0xFFFFF0, 1, 0, 0, 0)),  # auipc a0,0xfffff
        (0x02C58533, (592, 40, 44, 48, 1, 0, 0, 0)),  # mul a0,a1,a2
        (0x02C5C533, (596, 40, 44, 48, 1, 0, 0, 0)),  # div a0,a1,a2
        (0x0005258B, (531, 40, 44, 0, 1, 3, 1, 0)),  # OpenVM reveal a0,0(a1)
        (0x80058513, (512, 40, 44, 0xFFF800, 1, 0, 0, 0)),  # addi a0,a1,-2048
        (0x7FF58513, (512, 40, 44, 2047, 1, 0, 0, 0)),  # addi a0,a1,2047
        (0x80000063, (544, 0, 0, P - 4096, 1, 1, 0, 0)),  # beq zero,zero,-4096
        (0x7E000FE3, (544, 0, 0, 4094, 1, 1, 0, 0)),  # beq zero,zero,4094
        (0x800000EF, (560, 4, 0, P - 1048576, 1, 0, 1, 0)),  # jal ra,-1048576
        (0x7FFFF0EF, (560, 4, 0, 1048574, 1, 0, 1, 0)),  # jal ra,1048574
    ],
)
def test_known_machine_words_decode_registers_and_immediates(word, expected):
    assert decode_rv32im(word, 0x200008) == (0x200008, *expected)


@pytest.mark.parametrize(
    "word",
    [
        0xFFFFFFFF,
        0,
        0x00000001,
        0x04C58533,
        0x21F59513,
        0xFFF59567,
        0x00053003,
        0x00052063,
    ],
)
def test_unknown_or_reserved_instruction_fields_never_match_a_nearby_opcode(word):
    assert decode_rv32im(word, 0x200000) is None


def test_program_requires_explicit_bytes_and_checks_expected_fingerprint(tmp_path):
    path = tmp_path / "guest.elf"
    data = elf([0xFE010113, 0x00C58533])
    path.write_bytes(data)
    digest = hashlib.sha256(data).hexdigest()
    program = ProgramTable.from_elf(path, digest.upper())
    assert program.path == path.resolve() and program.sha256 == digest
    row = [0x200000, 512, 8, 8, 0xFFFFE0, 1, 0, 0, 0]
    assert program.is_row(row) is True
    for index in range(9):
        changed = list(row)
        changed[index] += 1
        assert program.is_row(changed) is not True
    assert program.is_row([0x200008, *row[1:]]) is None
    assert program.is_row(row[:-1]) is False
    assert program.is_row([True, *row[1:]]) is False
    with pytest.raises(TypeError):
        program.rows[0x200000] = tuple(row)
    with pytest.raises(InvalidProgram, match="SHA-256 mismatch"):
        ProgramTable.from_elf(path, "0" * 64)
    with pytest.raises(InvalidProgram, match="64 hexadecimal"):
        ProgramTable.from_elf(path, "not a hash")


def test_mutating_executable_bytes_changes_the_independent_table(tmp_path):
    path = tmp_path / "guest.elf"
    path.write_bytes(elf([0xFE010113]))
    original = ProgramTable.from_elf(path)
    row = original.rows[0x200000]
    path.write_bytes(elf([0xFF010113]))  # addi sp,sp,-16, different machine code
    modified = ProgramTable.from_elf(path)
    assert modified.sha256 != original.sha256
    assert modified.is_row(row) is False
    with pytest.raises(InvalidProgram, match="SHA-256 mismatch"):
        ProgramTable.from_elf(path, original.sha256)


@pytest.mark.parametrize(
    "offset,kind,value",
    [
        (4, "B", 2),  # ELF64
        (5, "B", 2),  # big endian
        (18, "H", 62),  # wrong architecture
        (16, "H", 1),  # relocatable object, no fixed program addresses
        (36, "I", 1),  # compressed instruction flag
        (42, "H", 16),  # undersized program headers
        (44, "H", 257),  # excessive header count
        (56, "I", 100_000),  # executable bytes beyond file
        (60, "I", 0x200001),  # unaligned virtual address
        (72, "I", 8),  # executable bss changes word layout
        (24, "I", 0x200004),  # entry outside the single instruction
    ],
)
def test_malformed_or_unsupported_elf_is_rejected(tmp_path, offset, kind, value):
    data = bytearray(elf([0xFE010113]))
    struct.pack_into("<" + kind, data, offset, value)
    path = tmp_path / "bad.elf"
    path.write_bytes(data)
    with pytest.raises(InvalidProgram):
        ProgramTable.from_elf(path)


def test_truncation_multiple_executable_segments_and_unknown_layout_are_rejected(
    tmp_path,
):
    path = tmp_path / "bad.elf"
    for data in (b"\x7fELF", elf([0xFE010113])[:-1], elf([0xFFFFFFFF])):
        path.write_bytes(data)
        with pytest.raises(InvalidProgram):
            ProgramTable.from_elf(path)
    # Two executable PT_LOAD headers cannot be concatenated speculatively:
    # that would assume the target transpiler's address-layout policy.
    data = bytearray(elf([0xFE010113]))
    struct.pack_into("<H", data, 44, 2)
    data[84:84] = data[52:84]
    struct.pack_into("<I", data, 56, 116)
    struct.pack_into("<I", data, 88, 116)
    path.write_bytes(data)
    with pytest.raises(InvalidProgram, match="exactly one"):
        ProgramTable.from_elf(path)


def test_known_one_word_system_instructions_preserve_pc_but_stay_undecided(tmp_path):
    path = tmp_path / "system.elf"
    path.write_bytes(elf([0x0000300B, 0x00000013, 0x00C58533]))  # HintInput; nop; add
    program = ProgramTable.from_elf(path)
    assert program.skipped == {0x200000, 0x200004}
    assert program.is_row([0x200000, 512, 40, 44, 48, 1, 1, 0, 0]) is None
    assert program.rows[0x200008] == (0x200008, 512, 40, 44, 48, 1, 1, 0, 0)


LOCAL_ELF = (
    Path(__file__).resolve().parents[3]
    / "powdr/openvm-riscv/guest-keccak/target/riscv32im-risc0-zkvm-elf/release/guest-keccak-stdin"
)


@pytest.mark.skipif(
    not LOCAL_ELF.is_file(), reason="local keccak executable not available"
)
def test_local_elf_independently_reconstructs_every_unoptimized_block_instruction():
    import json

    from src.paths import POWDR_DUMPS_DIR

    paths = sorted((POWDR_DUMPS_DIR / "guest-keccak").glob("*_000_unopt.json"))
    if not paths:
        pytest.skip("local keccak dumps not available")
    program = ProgramTable.from_elf(LOCAL_ELF)
    seen = 0
    for path in paths:
        for block in json.loads(path.read_text())["block"]["blocks"]:
            for i, instruction in enumerate(block["instructions"]):
                row = (block["start_pc"] + 4 * i, *instruction)
                assert program.is_row(row) is True, (path.name, row)
                seen += 1
    assert len(paths) == 61 and seen == 1190
