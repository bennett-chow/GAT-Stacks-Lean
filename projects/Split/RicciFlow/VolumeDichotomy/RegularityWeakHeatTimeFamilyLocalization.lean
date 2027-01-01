/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeFamily

/-! # The common-gap hypothesis supplies every spatial-test equation at once -/
noncomputable section
open Set MeasureTheory
namespace RicciFlow.VolumeDichotomy

/-- The simultaneous good-gap premise passed into the Baire callback gives
the weak time equations for all spatial tests on each one common open slab.
This applies to an arbitrary closed bad set supplied to that callback. -/
theorem weakHeatTime_family_equationOn_gap_of_FTC_off
    {I : Type*} {U q : I → ℝ → ℝ} {A B l r : ℝ} (hAB : A < B)
    (hq : ∀ i, IntervalIntegrable (q i) volume A B) {S : Set (Ioo A B)}
    (hgood : ∀ i, WeakHeatTimeGapFTCOff (U i) (q i) S)
    (hl : l ∈ Ioo A B) (hr : r ∈ Ioo A B) (hlr : l < r)
    (hgap : Disjoint (Subtype.val '' S) (Ioo l r)) :
    ∀ i, WeakHeatTimeEquationOn (U i) (q i) ⟨Ioo l r, isOpen_Ioo⟩ := by
  intro i
  have hl' : l ∈ uIcc A B := by rw [uIcc_of_le hAB.le]; exact ⟨hl.1.le, hl.2.le⟩
  have hr' : r ∈ uIcc A B := by rw [uIcc_of_le hAB.le]; exact ⟨hr.1.le, hr.2.le⟩
  apply weakHeatTime_equationOn_of_interval_FTC hlr
    ((hq i).mono_set (uIcc_subset_uIcc hl' hr'))
  have hordered (s : ℝ) (hs : s ∈ Ioo l r) (t : ℝ) (ht : t ∈ Ioo l r) (hst : s ≤ t) :
      (∫ u in s..t, q i u) = U i t - U i s := by
    rcases hst.eq_or_lt with hst | hst
    · subst t
      simp
    · have hsub : Ioo s t ⊆ Ioo l r :=
        fun _ hu => ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      exact hgood i s ⟨hl.1.trans hs.1, hs.2.trans hr.2⟩
        t ⟨hl.1.trans ht.1, ht.2.trans hr.2⟩ hst (hgap.mono_right hsub)
  intro s hs t ht
  by_cases hst : s ≤ t
  · exact hordered s hs t ht hst
  · have hh := hordered t ht s hs (le_of_not_ge hst)
    rw [intervalIntegral.integral_symm]
    linarith

end RicciFlow.VolumeDichotomy
