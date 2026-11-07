"""Compatibility entry point for the explicit RV32 zero-register experiment."""

from src.redesign.reference_memory import ZeroRegisterFact, add_zero_register_facts

__all__ = ["ZeroRegisterFact", "add_zero_register_facts"]
