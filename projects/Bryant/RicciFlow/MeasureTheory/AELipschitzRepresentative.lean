/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # A genuine Lipschitz representative from almost-everywhere two-point bounds -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace MeasureTheory.Measure
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- If almost every pair satisfies the same Lipschitz bound, a real function has a
globally Lipschitz representative with that constant. For two good rows, their common
set of good comparison points is dense because every open ball has positive measure. -/
theorem exists_lipschitz_representative_of_ae_dist (μ : Measure X) [IsOpenPosMeasure μ]
    (f : X → ℝ) {K : ℝ≥0}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, dist (f x) (f y) ≤ K * dist x y) :
    ∃ g : X → ℝ, LipschitzWith K g ∧ g =ᵐ[μ] f := by
  let S := {x : X | ∀ᵐ y ∂μ, dist (f x) (f y) ≤ K * dist x y}
  have hS : LipschitzOnWith K f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hall : ∀ᵐ z ∂μ, dist (f x) (f y) ≤ K * dist x z + K * dist y z := by
      filter_upwards [hx,hy] with z hz hz'
      exact (dist_triangle_right (f x) (f y) (f z)).trans (add_le_add hz hz')
    have hclosed : IsClosed {z : X | dist (f x) (f y) ≤ K * dist x z + K * dist y z} :=
      isClosed_le continuous_const (by fun_prop)
    have hy' := hclosed.closure_subset_iff.mpr (Subset.rfl) (μ.dense_of_ae hall y)
    simpa only [mem_ofPred_eq,dist_self,mul_zero,add_zero] using hy'
  obtain ⟨g,hg,he⟩ := hS.extend_real
  exact ⟨g,hg,h.mono fun _ hx => (he hx).symm⟩

end MeasureTheory.Measure
