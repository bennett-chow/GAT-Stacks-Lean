/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Measure.EssentialUnion
import RicciFlow.MeasureTheory.Measure.BallGrowthHausdorff
import RicciFlow.MeasureTheory.Rectifiable.Assembly

/-! Rectifiability from good pieces at a single fixed tolerance. This assembly
step does not require a dense family of centers, a Hausdorff density theorem,
or a limit in which the geometric parameters would change. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A finite Hausdorff-measure set is rectifiable if every small ball centered
on it admits a measurable rectifiable piece with uniformly subcritical residual
measure. The good piece may depend on the center and radius; the tolerance is
fixed. No existence of geometric good pieces is asserted here. -/
theorem countablyRectifiable_of_local_good_pieces (k : ℕ)
    {S : Set X} (hS : MeasurableSet S) (hfin : μH[(k : ℝ)] S ≠ ⊤)
    (C : ℝ≥0) (hC : 0 < C) (hC1 : C < 1) {R : ℝ} (hR : 0 < R)
    (hlocal : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ A : Set X, A ⊆ S ∧ MeasurableSet A ∧ CountablyRectifiable k A ∧
        μH[(k : ℝ)] ((S ∩ ball x r) \ A) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal r ^ k) :
    CountablyRectifiable k S := by
  classical
  let μ : Measure X := μH[(k : ℝ)]
  let F : Set (Set X) := {A | A ⊆ S ∧ MeasurableSet A ∧ CountablyRectifiable k A}
  let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hfin
  obtain ⟨D, hDF, hDc, hDa⟩ := exists_countable_subfamily_ae_cover (μ.restrict S) F
    (fun A hA => hA.2.1)
  have hDm : MeasurableSet (⋃₀ D) := MeasurableSet.sUnion hDc
    (fun A hA => (hDF hA).2.1)
  have hrem : MeasurableSet (S \ ⋃₀ D) := hS.diff hDm
  have hremfin : μ (S \ ⋃₀ D) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
  have hnull : μ (S \ ⋃₀ D) = 0 := by
    apply hausdorffMeasure_eq_zero_of_ball_bound_lt_one k hrem hremfin C hC hC1 hR
    intro x hx r hr hrR
    obtain ⟨A, hAS, hAm, hAr, hAb⟩ := hlocal x hx.1 r hr hrR
    have hAnull : μ (A \ ⋃₀ D) = 0 := by
      have h := hDa A ⟨hAS, hAm, hAr⟩
      rwa [Measure.restrict_apply' hS,
        inter_eq_left.mpr (sdiff_subset.trans hAS)] at h
    rw [Measure.restrict_apply isOpen_ball.measurableSet]
    calc
      μ (ball x r ∩ (S \ ⋃₀ D)) ≤ μ (((S ∩ ball x r) \ A) ∪ (A \ ⋃₀ D)) := by
        apply measure_mono
        intro y hy
        by_cases hyA : y ∈ A
        · exact Or.inr ⟨hyA, hy.2.2⟩
        · exact Or.inl ⟨⟨hy.2.1, hy.1⟩, hyA⟩
      _ ≤ μ ((S ∩ ball x r) \ A) + μ (A \ ⋃₀ D) := measure_union_le _ _
      _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
        rw [hAnull, add_zero]
        exact hAb
  exact CountablyRectifiable.of_countable_cover hDc (fun A hA => (hDF hA).2.2)
    hS.nullMeasurableSet hnull

end Metric
