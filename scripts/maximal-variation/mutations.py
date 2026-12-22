"""Alter one component of each consumer contract and require type mismatches."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit import main

# Each triple contains the original text, its replacement and the optional lint binder count.
main(__file__, "MaximalVariation", {
    "PaperLib.MeasureTheory.not_convMaximalVariationConjecture1D":
        ("¬ ConvMaximal", "ConvMaximal", 0),
    "PaperLib.MeasureTheory.exists_counterexample_close_to_box":
        ("6 + h / 3", "6 + h / 2", 4),
    "PaperLib.MeasureTheory.exists_essential_and_smooth_counterexample":
        ("0 < v ∧", "v = 0 ∧", 4),
    "PaperLib.MeasureTheory.collar_variation":
        ("collar (1 / 2)) univ = 6", "collar (1 / 2)) univ = 5", None),
    "MaximalVariation.refutation":
        ("¬ PaperLib", "PaperLib", None),
    "MaximalVariation.twoBox_gap":
        ("3 / 256", "0", None),
})
