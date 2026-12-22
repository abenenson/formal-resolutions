"""Alter one component of each consumer contract and require type mismatches."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit import main

# Each triple contains the original text, its replacement and the optional lint binder count.
main(__file__, "StiefelAugmentation", {
    "StiefelAugmentation.shortcut_of_intermediate": ("n < 2 * p", "n ≤ 2 * p", 4),
    "StiefelAugmentation.one_row_shortcut": ("Frame 3 2", "Frame 2 2", 0),
    "StiefelAugmentation.not_rowAugmentationConjecture":
        ("¬ RowAugmentationConjecture", "RowAugmentationConjecture", 0),
    "StiefelAugmentation.betaDist_matrix": ("betaDist β U V", "betaDist 1 U V", None),
    "StiefelAugmentation.curve_witness": ("0 < length 1 c", "0 = length 1 c", 4),
    "StiefelAugmentation.speed_bounds": ("√β * speed", "2 * speed", None),
    "StiefelAugmentation.length_bounds": ("length β c ≤ length", "length β c < length", None),
    "StiefelAugmentation.betaDist_bounds":
        ("betaDist β U V ≤ betaDist", "betaDist β U V < betaDist", None),
    "StiefelAugmentation.shortcut_interval": ("Set.Ioc", "Set.Icc", 4),
})
