/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketCharacteristics

/-! # Differentiating a spacetime scalar along the actual soliton characteristic -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]

/-- Differentiating along the prescribed negative potential gradient subtracts the
spatial drift from the physical time derivative of a smooth scalar. -/
theorem closedChart_derivative_along_soliton_characteristic (g : SmoothRiemannianMetric (𝓡 d) M)
    (f : M → ℝ) (F : ℝ → M → ℝ) (γ : ℝ → M) {t : ℝ}
    (smooth : MDifferentiableAt (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ) (Function.uncurry F) (t, γ t))
    (flow : HasMFDerivAt 𝓘(ℝ) (𝓡 d) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun g f (γ t)))) :
    HasDerivAt (fun s => F s (γ s)) (deriv (fun s => F s (γ t)) t -
      g.inner (γ t) (gradientFun g (F t) (γ t)) (gradientFun g f (γ t))) t := by
  have h : DifferentiableAt ℝ (fun s => F s (γ t)) t := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact smooth.comp t (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have der := hasDerivAt_along_curve g smooth flow.mdifferentiableAt h.hasDerivAt
  apply der.congr_deriv
  rw [flow.mfderiv]
  change _ + g.inner (γ t) _ ((1 : ℝ) • (-gradientFun g f (γ t))) = _
  rw [one_smul,map_neg,sub_eq_add_neg]

end RicciFlow.VolumeDichotomy
