"""After each test, check the log of every PolySolver it made (tests/log_check.py).

Forks included: they are kept alive until the check, as a fork is
discarded once it answers. Every answer of implies, bounded and entails
is checked as it is given, and no internal name stands for two
expressions among a solver and its forks.
"""

import pytest

from src.polysolver import PolySolver
from src.polysolver.proof import EqZero, Range, Written
from tests.log_check import check_answer, check_log, check_names, goals_fact


@pytest.fixture(autouse=True)
def _polysolver_logs_match_their_stores(monkeypatch):
    made: list = []
    init, implies = PolySolver.__init__, PolySolver.implies
    bounded, entails = PolySolver.bounded, PolySolver.entails

    def tracked(self, *args, **kwargs):
        init(self, *args, **kwargs)
        made.append(self)

    def checked(self, q, *args, **kwargs):
        verdict = implies(self, q, *args, **kwargs)
        check_answer(self, EqZero(Written.of(q)), verdict)
        return verdict

    def checked_bounded(self, e, hi, *args, **kwargs):
        verdict = bounded(self, e, hi, *args, **kwargs)
        check_answer(self, Range(Written.of(e), 0, hi), verdict)
        return verdict

    def checked_entails(self, goals, *args, **kwargs):
        goals = list(goals)
        verdict = entails(self, goals, *args, **kwargs)
        check_answer(self, goals_fact(goals), verdict)
        return verdict

    monkeypatch.setattr(PolySolver, "__init__", tracked)
    monkeypatch.setattr(PolySolver, "implies", checked)
    monkeypatch.setattr(PolySolver, "bounded", checked_bounded)
    monkeypatch.setattr(PolySolver, "entails", checked_entails)
    yield
    for s in made:
        check_log(s)
    check_names(made)
