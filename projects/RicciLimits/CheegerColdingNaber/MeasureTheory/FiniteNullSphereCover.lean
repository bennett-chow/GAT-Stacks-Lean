/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.FiniteVitaliBalls
import CheegerColdingNaber.MeasureTheory.NullSphereRadius

/-! Finite disjoint continuity balls from eventual small-scale conditions. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace MeasureTheory

/-- An eventual condition at every center can be retained while choosing
finitely many disjoint balls whose spheres are null and which cover all but an
arbitrarily small prescribed mass. -/
theorem exists_finite_disjoint_nullSphere_cover
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {S : Set X}
    (hS : MeasurableSet S) (hfin : μ S ≠ ∞) (P : X → ℝ → Prop)
    (hP : ∀ x ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ), P x r)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : Set (X × ℝ), v.Finite ∧
      (∀ a ∈ v, a.1 ∈ S ∧ 0 < a.2 ∧ P a.1 a.2 ∧ μ (sphere a.1 a.2) = 0) ∧
      v.PairwiseDisjoint (fun a => closedBall a.1 a.2) ∧
      μ (S \ ⋃ a ∈ v, closedBall a.1 a.2) < ε := by
  apply exists_finite_disjoint_closedBall_cover μ hS hfin
    (fun x r => P x r ∧ μ (sphere x r) = 0) ?_ hε
  intro x hx δ hδ
  obtain ⟨R, hR, hRP⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hP x hx)
  obtain ⟨r, hr, hnull⟩ := exists_null_sphere_radius μ x (lt_min hδ hR)
  exact ⟨r, hr.1, hr.2.trans_le (min_le_left _ _),
    hRP ⟨hr.1, (hr.2.trans_le (min_le_right _ _)).le⟩, hnull⟩
end MeasureTheory
