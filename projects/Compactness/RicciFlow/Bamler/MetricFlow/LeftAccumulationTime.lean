/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.NaturalTopology

/-! # Left-accumulation times of standard time sets

Criteria for `IsLeftAccumulationTime` (`NaturalTopology`): every time with an open interval of
the time set immediately to its left is a left-accumulation time. Hence every time of an open
set, of a left-open interval `(a, b]` and of a closed half-line `(-∞, a]` is one.
-/

open Set

namespace Bamler.MetricFlow

/-- A time with a nonempty open interval of `J` immediately to its left is a left-accumulation
time of `J`. -/
theorem isLeftAccumulationTime_of_Ioo_subset {J : Set ℝ} {a t : ℝ} (hat : a < t)
    (h : Ioo a t ⊆ J) : IsLeftAccumulationTime J t := by
  intro ε hε
  refine ⟨max (t - ε / 2) ((a + t) / 2), h ⟨?_, ?_⟩, ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  · exact max_lt (by linarith) (by linarith)
  · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · exact max_lt (by linarith) (by linarith)

/-- Every time of an open set of times is a left-accumulation time. -/
theorem isLeftAccumulationTime_of_isOpen {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) :
    IsLeftAccumulationTime J t := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ t ht
  refine isLeftAccumulationTime_of_Ioo_subset (a := t - r) (by linarith) fun s hs => hball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- Every time of a left-open, right-closed interval `(a, b]` is a left-accumulation time. -/
theorem isLeftAccumulationTime_Ioc {a b t : ℝ} (ht : t ∈ Ioc a b) :
    IsLeftAccumulationTime (Ioc a b) t :=
  isLeftAccumulationTime_of_Ioo_subset ht.1 fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩

/-- Every time of a closed half-line `(-∞, a]` is a left-accumulation time. -/
theorem isLeftAccumulationTime_Iic {a t : ℝ} (ht : t ≤ a) : IsLeftAccumulationTime (Iic a) t :=
  isLeftAccumulationTime_of_Ioo_subset (a := t - 1) (by linarith) fun _ hs =>
    (le_of_lt hs.2).trans ht

end Bamler.MetricFlow
