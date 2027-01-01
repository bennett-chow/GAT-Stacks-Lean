/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.WeakNode
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-! # Keeping a fixed factor under weak convergence

Test a product measure by integrating the spatial variable first.
The factor in the other variable stays fixed. For dominated convergence
the bound is the test ceiling times one common spatial mass.
-/

open Filter Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory

variable {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace (X × Z)]

/-- Weak convergence of masses on uniformly converging potentials
persists after taking the product with a fixed finite measure. -/
theorem IsWeaklyContinuousMass.prod_right {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
    (weak : IsWeaklyContinuousMass P m) (hm : IsLocalFixedMass P m)
    {b : ℕ → X → ℝ} {u : X → ℝ} (hb : ∀ j, b j ∈ P)
    (hu : TendstoUniformly b u atTop) (ν : Measure Z) [IsFiniteMeasure ν]
    (f : X × Z →ᵇ ℝ≥0) :
    Tendsto (fun j => ∫⁻ y, f y ∂(m (b j)).prod ν) atTop (𝓝 (∫⁻ y, f y ∂(m u).prod ν)) := by
  obtain ⟨mem, conv⟩ := weak b u hb hu
  have fin (v : X → ℝ) (hv : v ∈ P) : IsFiniteMeasure (m v) :=
    ⟨lt_top_iff_ne_top.mpr (hm.finite v hv)⟩
  have hf : Measurable (fun p : X × Z => (f p : ℝ≥0∞)) := f.continuous.measurable.coe_nnreal_ennreal
  let F (v : X → ℝ) (z : Z) := ∫⁻ x, (f (x, z) : ℝ≥0∞) ∂m v
  have split (v : X → ℝ) (hv : v ∈ P) :
      (∫⁻ y, f y ∂(m v).prod ν) = ∫⁻ z, F v z ∂ν := by
    let _ := fin v hv
    exact lintegral_prod_symm' _ hf
  rw [split u mem]
  simp_rw [fun j => split _ (hb j)]
  obtain ⟨K, hK⟩ := f.isBounded_range.bddAbove
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (K : ℝ≥0∞) * m u univ)
    (F := fun j => F (b j)) ?_ ?_ ?_ ?_
  · intro j
    let _ := fin _ (hb j)
    exact Measurable.lintegral_prod_left (f := fun x z => (f (x, z) : ℝ≥0∞)) hf
  · intro j
    filter_upwards with z
    have le (x : X) : (f (x, z) : ℝ≥0∞) ≤ K := ENNReal.coe_le_coe.mpr (hK ⟨(x, z), rfl⟩)
    exact (lintegral_mono (μ := m (b j)) le).trans_eq
      (by rw [lintegral_const, hm.mass _ (hb j) _ mem])
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hm.finite _ mem))
      (measure_ne_top _ _)
  · filter_upwards with z
    exact conv (f.compContinuous ⟨fun x => (x, z), continuous_id.prodMk continuous_const⟩)

end MeasureTheory
