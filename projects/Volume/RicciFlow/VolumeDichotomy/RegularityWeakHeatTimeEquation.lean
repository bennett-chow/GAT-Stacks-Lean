/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeBaire
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeTest

/-! # The local weak time equation from closed retained-time patches -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Distributions
namespace RicciFlow.VolumeDichotomy

/-- The actual weak-in-time equation `U' = q` on an open time domain. -/
def WeakHeatTimeEquationOn (U q : ℝ → ℝ) (Ω : Opens ℝ) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ), weakHeatTimeDefect U q φ = 0

/-- Restriction of a weak time equation uses the same scalar tests, extended
by zero as already built into Mathlib's test-function type. -/
theorem WeakHeatTimeEquationOn.mono {U q : ℝ → ℝ} {Ω J : Opens ℝ}
    (h : WeakHeatTimeEquationOn U q Ω) (hJ : J ≤ Ω) : WeakHeatTimeEquationOn U q J := by
  intro φ
  let ψ : 𝓓(Ω, ℝ) := weakHeatTimeRestrictTest φ (φ.tsupport_subset.trans hJ)
  exact h ψ

/-- Every compact subset of an open real interval is enclosed by a smaller
open interval with endpoints still inside the original domain. -/
theorem weakHeatTime_compact_enclosing_interval {K : Set ℝ} (hK : IsCompact K)
    {A B : ℝ} (hAB : A < B) (hsub : K ⊆ Ioo A B) :
    ∃ a b, a ∈ Ioo A B ∧ b ∈ Ioo A B ∧ a < b ∧ K ⊆ Ioo a b := by
  by_cases hne : K.Nonempty
  · obtain ⟨l, hl⟩ := hK.exists_isLeast hne
    obtain ⟨r, hr⟩ := hK.exists_isGreatest hne
    obtain ⟨hAl, hlB⟩ := hsub hl.1
    obtain ⟨hAr, hrB⟩ := hsub hr.1
    have hlr := hl.2 hr.1
    refine ⟨(A + l) / 2, (r + B) / 2, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith, ?_⟩
    intro t ht
    have hlt := hl.2 ht
    have htr := hr.2 ht
    exact ⟨by linarith, by linarith⟩
  · refine ⟨(2 * A + B) / 3, (A + 2 * B) / 3, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith, ?_⟩
    exact fun _ ht => (hne ⟨_, ht⟩).elim

/-- Strong end-user form of the Baire continuation: the actual smooth compact
time-test defect vanishes on the whole open time interval. The primitive FTC
and absolute continuity are derived inside the proof. -/
theorem weakHeatTime_equationOn_of_closed_retained_patch
    {U q : ℝ → ℝ} {A B : ℝ} (hAB : A < B)
    (hU : ContinuousOn U (Ioo A B)) (hq : IntervalIntegrable q volume A B)
    (hpatch : ∀ S : Set (Ioo A B), IsClosed S → S.Nonempty →
      ∃ V : Set (Ioo A B), IsOpen V ∧ (S ∩ V).Nonempty ∧
        ∀ s ∈ S ∩ V, ∀ t ∈ S ∩ V,
          (∫ u in s.val..t.val, q u) = U t.val - U s.val) :
    WeakHeatTimeEquationOn U q ⟨Ioo A B, isOpen_Ioo⟩ := by
  intro φ
  obtain ⟨a, b, ha, hb, hab, hφ⟩ :=
    weakHeatTime_compact_enclosing_interval φ.hasCompactSupport hAB φ.tsupport_subset
  have ha' : a ∈ uIcc A B := by rw [uIcc_of_le hAB.le]; exact ⟨ha.1.le, ha.2.le⟩
  have hb' : b ∈ uIcc A B := by rw [uIcc_of_le hAB.le]; exact ⟨hb.1.le, hb.2.le⟩
  have hqab : IntervalIntegrable q volume a b := hq.mono_set (uIcc_subset_uIcc ha' hb')
  apply weakHeatTimeDefect_eq_zero_of_FTC φ hab.le hqab
  · intro t ht
    exact weakHeatTime_FTC_on_interval_of_closed_patch hAB hU hq hpatch a ha t
      ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  · exact hφ

end RicciFlow.VolumeDichotomy
