/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Parabolic.Euclidean.Duhamel.Representation

/-! # The actual constant-diffusion limit has normalized heat jets

One fixed native square root of the limiting positive definite principal
matrix normalizes every age and every spatial jet. This uses the native
linear pullback and trace identities rather than introducing a new operator.
-/
noncomputable section
open Set
open DifferentialGeometry.Analysis.Parabolic.Euclidean
namespace RicciFlow.VolumeDichotomy.Closing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev V := EuclideanSpace ℝ ι

/-- The same bounded jets solving the actual constant-matrix equation pull
back to genuine Euclidean heat jets under its one fixed square root. -/
theorem constant_diffusion_pullback_heat_jets
    (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (u dtU : ℝ → BoundedContinuousFunction (V (ι := ι)) ℝ)
    (du : ℝ → BoundedContinuousFunction (V (ι := ι)) ((V (ι := ι)) →L[ℝ] ℝ))
    (d2u : ℝ → BoundedContinuousFunction (V (ι := ι))
      ((V (ι := ι)) →L[ℝ] (V (ι := ι)) →L[ℝ] ℝ))
    (htime : ∀ s : ℝ, 0 < s → HasDerivAt u (dtU s) s)
    (hspace : ∀ s : ℝ, 0 < s → ∀ x, HasFDerivAt (u s : V → ℝ) (du s x) x)
    (hspace2 : ∀ s : ℝ, 0 < s → ∀ x,
      HasFDerivAt (du s : V → V →L[ℝ] ℝ) (d2u s x) x)
    (hheat : ∀ s : ℝ, 0 < s → ∀ x, dtU s x = matrixLap A (d2u s x)) :
    let L := spdSqrtEquiv A hA
    ∀ s : ℝ, 0 < s →
      HasDerivAt (fun r => linPullBoundedContinuousFunction L (u r))
        (linPullBoundedContinuousFunction L (dtU s)) s ∧
      (∀ x, HasFDerivAt (linPullBoundedContinuousFunction L (u s) : V → ℝ)
        (pullJet1 L (du s) x) x) ∧
      (∀ x, HasFDerivAt (pullJet1 L (du s) : V → V →L[ℝ] ℝ)
        (pullJet2 L (d2u s) x) x) ∧
      linPullBoundedContinuousFunction L (dtU s) = coreLap (pullJet2 L (d2u s)) := by
  intro L s hs
  refine ⟨?_, fun x => linPull_fderiv L (u s) (du s) (hspace s hs) x,
    fun x => pullJet1_fderiv L (du s) (d2u s) (hspace2 s hs) x, ?_⟩
  · have h := (linPullBoundedContinuousFunctionCLM L).hasFDerivAt.comp_hasDerivAt s
      (htime s hs)
    exact h
  · ext x
    change dtU s (L x) = coreLap (pullJet2 L (d2u s)) x
    rw [coreLap_pullJet2_spd A hA (d2u s) x]
    exact hheat s hs (L x)

/-- The physical limiting metric density and the same fixed normalization
Jacobian cancel exactly. The principal matrix is the inverse of this metric
Gram matrix, so no independent normalization factor is supplied. -/
theorem constant_metric_density_mul_normalization_jacobian
    (G : Matrix ι ι ℝ) (hG : G.PosDef) :
    Real.sqrt G.det *
      |LinearMap.det
        ((spdSqrtEquiv G⁻¹ hG.inv : (V (ι := ι)) →L[ℝ] (V (ι := ι))) :
          (V (ι := ι)) →ₗ[ℝ] (V (ι := ι)))| = 1 := by
  rw [spdSqrt_det, abs_of_nonneg (Real.sqrt_nonneg _), Matrix.det_nonsing_inv]
  simp only [Ring.inverse_eq_inv, Real.sqrt_inv]
  exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hG.det_pos))

end RicciFlow.VolumeDichotomy.Closing
