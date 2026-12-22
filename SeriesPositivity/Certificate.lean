module
public import SeriesPositivity.Finite
import Mathlib.Tactic.IntervalCases

/-! # Kernel computations for gaps 10 through 238 -/

@[expose] public section
open PowerSeries Finset
namespace SeriesPositivity

namespace Finite

set_option maxHeartbeats 2000000

private theorem case5 : verify 5 := by decide +kernel
private theorem case6 : verify 6 := by decide +kernel
private theorem case7 : verify 7 := by decide +kernel
private theorem case8 : verify 8 := by decide +kernel
private theorem case9 : verify 9 := by decide +kernel
private theorem case10 : verify 10 := by decide +kernel
private theorem case11 : verify 11 := by decide +kernel
private theorem case12 : verify 12 := by decide +kernel
private theorem case13 : verify 13 := by decide +kernel
private theorem case14 : verify 14 := by decide +kernel
private theorem case15 : verify 15 := by decide +kernel
private theorem case16 : verify 16 := by decide +kernel
private theorem case17 : verify 17 := by decide +kernel
private theorem case18 : verify 18 := by decide +kernel
private theorem case19 : verify 19 := by decide +kernel
private theorem case20 : verify 20 := by decide +kernel
private theorem case21 : verify 21 := by decide +kernel
private theorem case22 : verify 22 := by decide +kernel
private theorem case23 : verify 23 := by decide +kernel
private theorem case24 : verify 24 := by decide +kernel
private theorem case25 : verify 25 := by decide +kernel
private theorem case26 : verify 26 := by decide +kernel
private theorem case27 : verify 27 := by decide +kernel
private theorem case28 : verify 28 := by decide +kernel
private theorem case29 : verify 29 := by decide +kernel
private theorem case30 : verify 30 := by decide +kernel
private theorem case31 : verify 31 := by decide +kernel
private theorem case32 : verify 32 := by decide +kernel
private theorem case33 : verify 33 := by decide +kernel
private theorem case34 : verify 34 := by decide +kernel
private theorem case35 : verify 35 := by decide +kernel
private theorem case36 : verify 36 := by decide +kernel
private theorem case37 : verify 37 := by decide +kernel
private theorem case38 : verify 38 := by decide +kernel
private theorem case39 : verify 39 := by decide +kernel
private theorem case40 : verify 40 := by decide +kernel
private theorem case41 : verify 41 := by decide +kernel
private theorem case42 : verify 42 := by decide +kernel
private theorem case43 : verify 43 := by decide +kernel
private theorem case44 : verify 44 := by decide +kernel
private theorem case45 : verify 45 := by decide +kernel
private theorem case46 : verify 46 := by decide +kernel
private theorem case47 : verify 47 := by decide +kernel
private theorem case48 : verify 48 := by decide +kernel
private theorem case49 : verify 49 := by decide +kernel
private theorem case50 : verify 50 := by decide +kernel
private theorem case51 : verify 51 := by decide +kernel
private theorem case52 : verify 52 := by decide +kernel
private theorem case53 : verify 53 := by decide +kernel
private theorem case54 : verify 54 := by decide +kernel
private theorem case55 : verify 55 := by decide +kernel
private theorem case56 : verify 56 := by decide +kernel
private theorem case57 : verify 57 := by decide +kernel
private theorem case58 : verify 58 := by decide +kernel
private theorem case59 : verify 59 := by decide +kernel
private theorem case60 : verify 60 := by decide +kernel
private theorem case61 : verify 61 := by decide +kernel
private theorem case62 : verify 62 := by decide +kernel
private theorem case63 : verify 63 := by decide +kernel
private theorem case64 : verify 64 := by decide +kernel
private theorem case65 : verify 65 := by decide +kernel
private theorem case66 : verify 66 := by decide +kernel
private theorem case67 : verify 67 := by decide +kernel
private theorem case68 : verify 68 := by decide +kernel
private theorem case69 : verify 69 := by decide +kernel
private theorem case70 : verify 70 := by decide +kernel
private theorem case71 : verify 71 := by decide +kernel
private theorem case72 : verify 72 := by decide +kernel
private theorem case73 : verify 73 := by decide +kernel
private theorem case74 : verify 74 := by decide +kernel
private theorem case75 : verify 75 := by decide +kernel
private theorem case76 : verify 76 := by decide +kernel
private theorem case77 : verify 77 := by decide +kernel
private theorem case78 : verify 78 := by decide +kernel
private theorem case79 : verify 79 := by decide +kernel
private theorem case80 : verify 80 := by decide +kernel
private theorem case81 : verify 81 := by decide +kernel
private theorem case82 : verify 82 := by decide +kernel
private theorem case83 : verify 83 := by decide +kernel
private theorem case84 : verify 84 := by decide +kernel
private theorem case85 : verify 85 := by decide +kernel
private theorem case86 : verify 86 := by decide +kernel
private theorem case87 : verify 87 := by decide +kernel
private theorem case88 : verify 88 := by decide +kernel
private theorem case89 : verify 89 := by decide +kernel
private theorem case90 : verify 90 := by decide +kernel
private theorem case91 : verify 91 := by decide +kernel
private theorem case92 : verify 92 := by decide +kernel
private theorem case93 : verify 93 := by decide +kernel
private theorem case94 : verify 94 := by decide +kernel
private theorem case95 : verify 95 := by decide +kernel
private theorem case96 : verify 96 := by decide +kernel
private theorem case97 : verify 97 := by decide +kernel
private theorem case98 : verify 98 := by decide +kernel
private theorem case99 : verify 99 := by decide +kernel
private theorem case100 : verify 100 := by decide +kernel
private theorem case101 : verify 101 := by decide +kernel
private theorem case102 : verify 102 := by decide +kernel
private theorem case103 : verify 103 := by decide +kernel
private theorem case104 : verify 104 := by decide +kernel
private theorem case105 : verify 105 := by decide +kernel
private theorem case106 : verify 106 := by decide +kernel
private theorem case107 : verify 107 := by decide +kernel
private theorem case108 : verify 108 := by decide +kernel
private theorem case109 : verify 109 := by decide +kernel
private theorem case110 : verify 110 := by decide +kernel
private theorem case111 : verify 111 := by decide +kernel
private theorem case112 : verify 112 := by decide +kernel
private theorem case113 : verify 113 := by decide +kernel
private theorem case114 : verify 114 := by decide +kernel
private theorem case115 : verify 115 := by decide +kernel
private theorem case116 : verify 116 := by decide +kernel
private theorem case117 : verify 117 := by decide +kernel
private theorem case118 : verify 118 := by decide +kernel
private theorem case119 : verify 119 := by decide +kernel

/-- Intermediate gaps, certified one at a time to bound kernel memory. -/
theorem intermediate (m : ℕ) (lo : 5 ≤ m) (hi : m < 120) : Good (2*m) := by
  apply sound lo
  interval_cases m
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19
  · exact case20
  · exact case21
  · exact case22
  · exact case23
  · exact case24
  · exact case25
  · exact case26
  · exact case27
  · exact case28
  · exact case29
  · exact case30
  · exact case31
  · exact case32
  · exact case33
  · exact case34
  · exact case35
  · exact case36
  · exact case37
  · exact case38
  · exact case39
  · exact case40
  · exact case41
  · exact case42
  · exact case43
  · exact case44
  · exact case45
  · exact case46
  · exact case47
  · exact case48
  · exact case49
  · exact case50
  · exact case51
  · exact case52
  · exact case53
  · exact case54
  · exact case55
  · exact case56
  · exact case57
  · exact case58
  · exact case59
  · exact case60
  · exact case61
  · exact case62
  · exact case63
  · exact case64
  · exact case65
  · exact case66
  · exact case67
  · exact case68
  · exact case69
  · exact case70
  · exact case71
  · exact case72
  · exact case73
  · exact case74
  · exact case75
  · exact case76
  · exact case77
  · exact case78
  · exact case79
  · exact case80
  · exact case81
  · exact case82
  · exact case83
  · exact case84
  · exact case85
  · exact case86
  · exact case87
  · exact case88
  · exact case89
  · exact case90
  · exact case91
  · exact case92
  · exact case93
  · exact case94
  · exact case95
  · exact case96
  · exact case97
  · exact case98
  · exact case99
  · exact case100
  · exact case101
  · exact case102
  · exact case103
  · exact case104
  · exact case105
  · exact case106
  · exact case107
  · exact case108
  · exact case109
  · exact case110
  · exact case111
  · exact case112
  · exact case113
  · exact case114
  · exact case115
  · exact case116
  · exact case117
  · exact case118
  · exact case119
