/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.BufferedVitaliCover

/-! Removing exceptional centers before constructing an actual finite cover. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- Almost-everywhere admissibility suffices for the actual finite buffered
cover. A measurable null exceptional set is removed before applying Vitali;
the conclusion still measures the uncovered part of the original set. -/
theorem exists_finite_buffered_continuity_cover_of_ae
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {S : Set X}
    (hS : MeasurableSet S) (hfin : μ S ≠ ∞) (P : X → ℝ → Prop)
    (hP : ∀ᵐ x ∂μ.restrict S, ∀ᶠ R in 𝓝[>] (0 : ℝ), P x R)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : Set (X × ℝ), v.Finite ∧ ∃ (r : v → ℝ) (d : ℝ≥0),
      0 < d ∧
      (∀ j : v, j.val.1 ∈ S ∧ 0 < r j ∧ r j < j.val.2 ∧ P j.val.1 j.val.2) ∧
      (∀ j : v, μ (frontier (ball j.val.1 (r j))) = 0) ∧
      (∀ j k : v, j ≠ k → ∀ x ∈ closedBall j.val.1 (r j),
        ∀ y ∈ closedBall k.val.1 (r k), (d : ℝ) ≤ dist x y) ∧
      μ (S \ ⋃ j : v, ball j.val.1 (r j)) < ε := by
  classical
  let Q (x : X) := ∀ᶠ R in 𝓝[>] (0 : ℝ), P x R
  have hq : ∀ᵐ x ∂μ, x ∈ S → Q x := (ae_restrict_iff' hS).mp hP
  have hbad : μ (S \ {x | Q x}) = 0 := by
    rw [show S \ {x | Q x} = {x | ¬(x ∈ S → Q x)} by ext x; simp]
    exact ae_iff.mp hq
  obtain ⟨N, hbadN, hNm, hNzero⟩ := exists_measurable_superset_of_null hbad
  have hgood : ∀ x ∈ S \ N, Q x := by
    intro x hx
    by_contra hnx
    exact hx.2 (hbadN ⟨hx.1, hnx⟩)
  have hfinite : μ (S \ N) ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
  obtain ⟨v, hv, r, d, hd, hp, hbd, hsep, hmass⟩ :=
    exists_finite_buffered_continuity_cover μ (hS.diff hNm) hfinite P hgood hε
  have heq : S \ N =ᵐ[μ] S :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hNzero)
  have hm : μ (S \ ⋃ j : v, ball j.val.1 (r j)) < ε := by
    rw [← measure_congr (ae_eq_set_sdiff heq Filter.EventuallyEq.rfl)]
    exact hmass
  exact ⟨v, hv, r, d, hd, fun j => ⟨(hp j).1.1, (hp j).2⟩, hbd, hsep, hm⟩
end MeasureTheory
