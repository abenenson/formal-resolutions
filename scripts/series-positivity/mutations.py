"""Reject reversal of the rational claim and a changed real constant term."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit import main

main(__file__, "SeriesPositivity", {
    "Combinatorics.thinnedExpReciprocal":
        ("ThinnedExpReciprocalConjecture", "¬ ThinnedExpReciprocalConjecture", 0),
    "Combinatorics.egsCoefficients": ("c 0 = 1", "c 0 = 0", 11),
})
