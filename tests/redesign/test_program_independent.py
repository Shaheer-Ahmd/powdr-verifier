"""Independent ELF layout checks against the pinned loader's PC convention."""

import struct

import pytest

from src.redesign.program import InvalidProgram, ProgramTable, decode_rv32im
from tests.redesign.test_program import elf


def _with_data_segment(words, *, data_address=0x1FF000, data_first=True):
    """Add a nonexecutable PT_LOAD preceding executable code in header order."""
    original = elf(words)
    header = bytearray(original[:52])
    struct.pack_into("<H", header, 44, 2)
    code = original[84:]
    executable = struct.pack(
        "<8I", 1, 116, 0x200000, 0x12340000, len(code), len(code), 5, 4
    )
    data = struct.pack(
        "<8I", 1, 116 + len(code), data_address, data_address, 4, 4, 6, 4
    )
    return (
        bytes(header)
        + (data + executable if data_first else executable + data)
        + code
        + bytes(4)
    )


@pytest.mark.parametrize("data_first", [True, False])
def test_nonexecutable_segment_and_physical_address_do_not_shift_program_pcs(
    tmp_path, data_first
):
    path = tmp_path / "data-before-code.elf"
    path.write_bytes(
        _with_data_segment([0xFE010113, 0x00C58533], data_first=data_first)
    )
    table = ProgramTable.from_elf(path)
    # The pinned OpenVM loader uses executable virtual addresses, ignoring
    # p_paddr and data-segment placement when constructing its PC table.
    assert set(table.rows) == {0x200000, 0x200004}
    assert table.rows[0x200000][1] == 512
    assert table.rows[0x200004][1:5] == (512, 40, 44, 48)


def test_overlapping_data_load_segment_cannot_override_instruction_bytes(tmp_path):
    path = tmp_path / "overlap.elf"
    path.write_bytes(_with_data_segment([0xFE010113], data_address=0x200000))
    with pytest.raises(InvalidProgram, match="overlapping PT_LOAD"):
        ProgramTable.from_elf(path)


def test_unknown_extension_aborts_the_whole_program_table(tmp_path):
    path = tmp_path / "unknown-extension.elf"
    # A future extension may consume or emit multiple words. Accepting the
    # ADDs around it while assuming PC+=4 could certify the wrong program.
    path.write_bytes(elf([0x00C58533, 0x0000005B, 0x00C58533]))
    with pytest.raises(InvalidProgram, match="unsupported instruction layout"):
        ProgramTable.from_elf(path)


@pytest.mark.parametrize("pc", [-4, 1, 0x40000000, True])
def test_noncanonical_or_unaligned_pc_is_never_decoded(pc):
    assert decode_rv32im(0x00C58533, pc) is None
