"""Independent PC rows from an explicitly supplied RV32IM ELF executable.

No dump, ``block`` record, powdr library, external disassembler, or OpenVM
transpiler is used. ELF32 little-endian executable words are decoded here.
The row convention is OpenVM RV32IM's [pc, opcode, a, b, c, d, e, f, g];
the instruction and operand encodings follow the local OpenVM v2 RV32IM
ISA (rv32im/transpiler instructions.rs, rrs.rs and transpiler/util.rs).

The conservative loader requires one executable PT_LOAD segment, aligned
32-bit instructions, and known one-to-one instruction layouts. It rejects
compressed or unknown extension encodings because these could change the
relationship between ELF addresses and OpenVM program counters. Known
single-word system instructions and writes to x0 have no table row here;
their layouts are checked solely to preserve the PC correspondence.

The path is always explicit. SHA-256 provenance is recorded, and an optional
expected fingerprint is checked before parsing. Choosing the correct guest
executable is the caller's input; matching rows never uses dump metadata.
"""

from __future__ import annotations

import hashlib
import re
import struct
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from itertools import pairwise
from pathlib import Path
from types import MappingProxyType

from src.polysolver import BABYBEAR

MAX_PC = (1 << 30) - 1
Row = tuple[int, ...]


class InvalidProgram(ValueError):
    """The artifact or its layout is not one this independent decoder supports."""


@dataclass(frozen=True)
class ProgramTable:
    path: Path
    sha256: str
    rows: Mapping[int, Row]
    skipped: frozenset[int]

    @classmethod
    def from_elf(
        cls, path: Path | str, expected_sha256: str | None = None
    ) -> ProgramTable:
        path = Path(path).resolve(strict=True)
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if expected_sha256 is not None:
            if not re.fullmatch(r"[0-9a-fA-F]{64}", expected_sha256):
                raise InvalidProgram(
                    "expected SHA-256 must contain 64 hexadecimal digits"
                )
            if digest != expected_sha256.lower():
                raise InvalidProgram(
                    f"program SHA-256 mismatch: expected {expected_sha256}, got {digest}"
                )
        base, words = _executable_words(data)
        rows, skipped = {}, set()
        for i, word in enumerate(words):
            pc = base + i * 4
            row = decode_rv32im(word, pc)
            if row is None:
                if not _known_one_to_one(word):
                    raise InvalidProgram(
                        f"unsupported instruction layout at PC {pc}: 0x{word:08x}"
                    )
                skipped.add(pc)
            else:
                rows[pc] = row
        return cls(path, digest, MappingProxyType(rows), frozenset(skipped))

    def is_row(self, args: Sequence[int]) -> bool | None:
        """Check a PC tuple; unsupported/missing PCs stay undecided (None)."""
        if len(args) != 9 or any(
            type(v) is not int or not 0 <= v < BABYBEAR for v in args
        ):
            return False
        expected = self.rows.get(args[0])
        return None if expected is None else tuple(args) == expected


def _executable_words(data: bytes) -> tuple[int, tuple[int, ...]]:
    if len(data) < 52:
        raise InvalidProgram("truncated ELF header")
    header = struct.unpack_from("<16sHHIIIIIHHHHHH", data)
    (
        ident,
        kind,
        machine,
        version,
        entry,
        phoff,
        _,
        flags,
        size,
        phsize,
        phnum,
        _,
        _,
        _,
    ) = header
    if ident[:7] != b"\x7fELF\x01\x01\x01":
        raise InvalidProgram("expected ELF32 little-endian version 1")
    if kind != 2 or machine != 243 or version != 1 or size != 52:
        raise InvalidProgram("expected a RISC-V ELF32 executable")
    if flags != 0:
        raise InvalidProgram(
            "ELF ISA/ABI flags are unsupported (compressed/RVE/float layout)"
        )
    if (
        phsize != 32
        or not 1 <= phnum <= 256
        or phoff < 52
        or phoff + phsize * phnum > len(data)
    ):
        raise InvalidProgram("invalid ELF program-header table")
    executable = []
    intervals = []
    for i in range(phnum):
        typ, offset, address, _, filesz, memsz, permissions, _ = struct.unpack_from(
            "<8I", data, phoff + i * phsize
        )
        if typ != 1:
            continue
        if (
            filesz > memsz
            or offset + filesz > len(data)
            or address + memsz > MAX_PC + 1
        ):
            raise InvalidProgram("invalid PT_LOAD segment bounds")
        if memsz:
            intervals.append((address, address + memsz))
        if permissions & 1:
            if address % 4 or filesz % 4 or not filesz or filesz != memsz:
                raise InvalidProgram(
                    "executable segment must contain aligned file-backed words"
                )
            executable.append((address, offset, filesz))
    if len(executable) != 1:
        raise InvalidProgram("exactly one executable PT_LOAD segment is required")
    intervals.sort()
    if any(left[1] > right[0] for left, right in pairwise(intervals)):
        raise InvalidProgram("overlapping PT_LOAD segments are unsupported")
    base, offset, filesz = executable[0]
    if entry % 4 or not base <= entry < base + filesz:
        raise InvalidProgram(
            "entry point must be an instruction in the executable segment"
        )
    return base, struct.unpack_from(f"<{filesz // 4}I", data, offset)


def _signed(value: int, bits: int) -> int:
    return value - (1 << bits) if value & (1 << (bits - 1)) else value


def decode_rv32im(word: int, pc: int) -> Row | None:
    """One standard RV32IM word as an OpenVM PC row, or None if unsupported.

    Invalid funct fields are never interpreted as a nearby valid opcode.
    Constants in rows are canonical BabyBear representatives, while ALU
    immediates use 24 bits and load/store immediates use 16 bits plus a sign
    flag, as required by the OpenVM chips.
    """
    if (
        type(word) is not int
        or not 0 <= word < 1 << 32
        or type(pc) is not int
        or not 0 <= pc <= MAX_PC
        or pc % 4
    ):
        return None
    opcode, rd, funct3, rs1, rs2, funct7 = (
        word & 0x7F,
        (word >> 7) & 31,
        (word >> 12) & 7,
        (word >> 15) & 31,
        (word >> 20) & 31,
        word >> 25,
    )
    imm = _signed(word >> 20, 12)
    a, b = 4 * rd, 4 * rs1

    def row(op, a=a, b=b, c=0, d=1, e=0, f=0, g=0):
        return (pc, op, a, b, c % BABYBEAR, d, e, f, g)

    if opcode == 0x33 and rd:
        ops = {
            (0, 0): 512,
            (0x20, 0): 513,
            (0, 4): 514,
            (0, 6): 515,
            (0, 7): 516,
            (0, 1): 517,
            (0, 5): 518,
            (0x20, 5): 519,
            (0, 2): 520,
            (0, 3): 521,
            **{(1, f): 592 + f for f in range(8)},
        }
        op = ops.get((funct7, funct3))
        return None if op is None else row(op, c=4 * rs2, e=0 if funct7 == 1 else 1)
    if opcode == 0x13 and rd:
        if funct3 in (1, 5):
            op = {(0, 1): 517, (0, 5): 518, (0x20, 5): 519}.get((funct7, funct3))
            return None if op is None else row(op, c=rs2)
        op = {0: 512, 2: 520, 3: 521, 4: 514, 6: 515, 7: 516}.get(funct3)
        return None if op is None else row(op, c=imm & 0xFFFFFF)
    if opcode == 0x03:
        op = {0: 534, 1: 535, 2: 528, 4: 529, 5: 530}.get(funct3)
        return (
            None
            if op is None
            else row(op, c=imm & 0xFFFF, e=2, f=int(rd != 0), g=int(imm < 0))
        )
    if opcode == 0x23:
        op = {0: 533, 1: 532, 2: 531}.get(funct3)
        imm = _signed(((word >> 25) << 5) | ((word >> 7) & 31), 12)
        return (
            None
            if op is None
            else row(op, a=4 * rs2, c=imm & 0xFFFF, e=2, f=1, g=int(imm < 0))
        )
    if opcode == 0x63:
        op = {0: 544, 1: 545, 4: 549, 5: 551, 6: 550, 7: 552}.get(funct3)
        imm = _signed(
            ((word >> 31) << 12)
            | (((word >> 7) & 1) << 11)
            | (((word >> 25) & 63) << 5)
            | (((word >> 8) & 15) << 1),
            13,
        )
        return None if op is None else row(op, a=4 * rs1, b=4 * rs2, c=imm, e=1)
    if opcode == 0x6F:
        imm = _signed(
            ((word >> 31) << 20)
            | (((word >> 12) & 255) << 12)
            | (((word >> 20) & 1) << 11)
            | (((word >> 21) & 1023) << 1),
            21,
        )
        return row(560, b=0, c=imm, f=int(rd != 0))
    if opcode == 0x67 and funct3 == 0:
        return row(565, c=imm & 0xFFFF, f=int(rd != 0), g=int(imm < 0))
    if opcode == 0x37 and rd:
        return row(561, b=0, c=word >> 12, f=1)
    if opcode == 0x17 and rd:
        return row(576, b=0, c=(word & 0xFFFFF000) >> 8)
    if opcode == 0x0B and funct3 == 2:
        # OpenVM's one-word REVEAL is STOREW in output address space 3.
        # Its custom I-type encoding puts the pointer register in rd and
        # the value register in rs1, unlike the standard S-type encoding.
        return row(531, a=4 * rs1, b=4 * rd, c=imm & 0xFFFF, e=3, f=1, g=int(imm < 0))
    return None


def _known_one_to_one(word: int) -> bool:
    """Known skipped layouts; an unknown extension cannot silently shift PCs."""
    opcode, funct3 = word & 127, (word >> 12) & 7
    rd = (word >> 7) & 31
    if rd == 0 and opcode in (0x13, 0x33, 0x17, 0x37):
        # Decode the same encoding with rd=1 to validate its other fields;
        # OpenVM translates valid writes to x0 to a one-word PHANTOM NOP.
        return decode_rv32im(word | (1 << 7), 0) is not None
    if opcode == 0x0B:
        immediate = _signed(word >> 20, 12)
        if funct3 == 0:
            return 0 <= immediate <= 255  # TERMINATE byte exit code
        if funct3 == 1:
            return immediate in (0, 1)  # HINT_STOREW / HINT_BUFFER
        if funct3 == 2:
            return True  # REVEAL store is a one-word I-type instruction
        if funct3 == 3:
            return immediate in (0, 1, 2)  # HintInput, PrintStr, HintRandom
    return False
