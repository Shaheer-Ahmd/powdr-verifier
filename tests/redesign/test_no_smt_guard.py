"""A no-SMT measurement must fail before importing or launching a solver."""

import importlib
import subprocess

import pytest

from experiments.no_smt.benchmark import NoSMT


def test_guard_rejects_solver_imports_and_processes():
    with NoSMT() as guard:
        with pytest.raises(RuntimeError, match="SMT import forbidden"):
            importlib.import_module("cvc5")
        with pytest.raises(RuntimeError, match="subprocess forbidden"):
            subprocess.run(["z3", "-version"], check=True)
        assert guard.blocked == 2


def test_guard_restores_process_api_after_failure():
    original = subprocess.Popen
    with pytest.raises(RuntimeError), NoSMT():
        subprocess.run(["z3", "-version"], check=True)
    assert subprocess.Popen is original
