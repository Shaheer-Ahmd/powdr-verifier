"""After each test, check the log of every PolySolver it made (tests/log_check.py).

Forks included: they are kept alive until the check, as a fork is
discarded once it answers. Every answer of implies is checked as it is
given, and no internal name stands for two expressions among a solver
and its forks.
"""

import pytest

from src.polysolver import PolySolver
from tests.log_check import check_answer, check_log, check_names


@pytest.fixture(autouse=True)
def _polysolver_logs_match_their_stores(monkeypatch):
    made: list = []
    init, implies = PolySolver.__init__, PolySolver.implies

    def tracked(self, *args, **kwargs):
        init(self, *args, **kwargs)
        made.append(self)

    def checked(self, q, *args, **kwargs):
        verdict = implies(self, q, *args, **kwargs)
        check_answer(self, q, verdict)
        return verdict

    monkeypatch.setattr(PolySolver, "__init__", tracked)
    monkeypatch.setattr(PolySolver, "implies", checked)
    yield
    for s in made:
        check_log(s)
    check_names(made)
