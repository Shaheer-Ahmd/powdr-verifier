"""After each test, check the log of every PolySolver it made (tests/log_check.py).

Forks included: they are kept alive until the check, as a fork is
discarded once it answers.
"""

import pytest

from src.polysolver import PolySolver
from tests.log_check import check_log


@pytest.fixture(autouse=True)
def _polysolver_logs_match_their_stores(monkeypatch):
    made: list = []
    init = PolySolver.__init__

    def tracked(self, *args, **kwargs):
        init(self, *args, **kwargs)
        made.append(self)

    monkeypatch.setattr(PolySolver, "__init__", tracked)
    yield
    for s in made:
        check_log(s)
