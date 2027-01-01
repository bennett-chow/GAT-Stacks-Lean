/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitzAlgebra
import CheegerColdingNaber.Topology.MetricSpace.LipschitzScalarCombination

/-! Continuous dependence of pointwise upper slopes on finite coefficients. -/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BigOperators

/-- The actual pointwise slope of a finite combination depends continuously on
its coefficients; the estimate uses their canonical supremum metric. -/
theorem LipschitzWith.pointwiseLipschitz_combination_lipschitz
    {X ι : Type*} [MetricSpace X] [Fintype ι]
    {F : ι → X → ℝ} (hF : ∀ j, LipschitzWith 1 (F j)) (x : X) :
    LipschitzWith (Fintype.card ι)
      (fun c : ι → ℝ => (pointwiseLipschitz (fun y => ∑ j, c j * F j y) x).toReal) := by
  classical
  let f := fun c : ι → ℝ => fun y => ∑ j, c j * F j y
  have hf (c : ι → ℝ) := LipschitzWith.finset_scalar_combination hF c
  have hsub (c d : ι → ℝ) : LipschitzWith (∑ j, ‖c j - d j‖₊)
      (fun y => f c y - f d y) := by
    simpa only [f, sub_mul, Finset.sum_sub_distrib] using
      LipschitzWith.finset_scalar_combination hF (fun j => c j - d j)
  have hbound (c d : ι → ℝ) : (∑ j, ‖c j - d j‖₊ : ℝ≥0) ≤
      (Fintype.card ι : ℝ) * dist c d := by
    simp only [NNReal.coe_sum, coe_nnnorm, ← dist_eq_norm]
    calc
      ∑ j, dist (c j) (d j) ≤ ∑ _j : ι, dist c d :=
        Finset.sum_le_sum fun j _ => dist_le_pi_dist c d j
      _ = _ := by simp
  apply LipschitzWith.of_dist_le_mul
  intro c d
  rw [Real.dist_eq, abs_le]
  have h1 := (hf d).pointwiseLipschitz_toReal_sub_le (hsub c d) x
  have h2 := (hf c).pointwiseLipschitz_toReal_sub_le (hsub d c) x
  have hc := hbound c d
  have hd := hbound d c
  rw [dist_comm d c] at hd
  change (pointwiseLipschitz (f c) x).toReal -
    (pointwiseLipschitz (f d) x).toReal ≤ _ at h1
  change (pointwiseLipschitz (f d) x).toReal -
    (pointwiseLipschitz (f c) x).toReal ≤ _ at h2
  simp only [NNReal.coe_natCast]
  constructor <;> linarith
