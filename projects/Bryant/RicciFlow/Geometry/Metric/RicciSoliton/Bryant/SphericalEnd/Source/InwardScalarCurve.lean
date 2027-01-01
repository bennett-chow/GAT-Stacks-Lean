/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PotentialExhaustion
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-! # Local inward derivatives of the potential and reciprocal scalar curvature

Along minus the potential gradient, Hamilton's steady scalar equation gives
the derivative of the reciprocal scalar directly in terms of the cylindrical
curvature ratios. The local curve exists on each uniformizing ball.
-/

open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

set_option backward.isDefEq.respectTransparency false in
/-- A local curve that realizes both inward derivatives, in unnormalized soliton units. -/
theorem exists_inward_scalar_curve (hs : gradientRicciSoliton g (-f) 0) (p : M)
    (hp : metricScalarAt g p ≠ 0) :
    ∃ γ : ℝ → M, γ 0 = p ∧
      HasDerivAt (fun t => (metricScalarAt g (γ t))⁻¹)
        (-(ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ p / metricScalarAt g p ^ 2 +
          2 * (normSq0S g p 2 (metricRicciAt g p) / metricScalarAt g p ^ 2))) 0 ∧
      HasDerivAt (fun t => f (γ t)) (-(normGradSqFun g f p)) 0 := by
  let Z := -(gradG g f)
  obtain ⟨γ,hγ,hsol⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (I := I₄)
    (v := fun x => Z x) (x₀ := p) 0 (Z.contMDiff.contMDiffAt.of_le (by simp))
  have eval (u : C^∞⟮I₄, M; ℝ⟯) : HasDerivAt (fun t => u (γ t))
      (-(mvfderiv I₄ u p (gradFun g f p))) 0 := by
    have hd := (u.contMDiff.mdifferentiable (by simp) (γ 0)).hasMFDerivAt.comp 0 hsol.hasMFDerivAt
    have hd' : HasFDerivAt (u ∘ γ) ((mfderiv I₄ 𝓘(ℝ, ℝ) u (γ 0)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (γ 0)))) 0 := hasMFDerivAt_iff_hasFDerivAt.mp hd
    apply hd'.hasDerivAt.congr_deriv
    change mvfderiv I₄ u (γ 0) ((1 : ℝ) • Z (γ 0)) = _
    rw [one_smul, hγ]
    change mvfderiv I₄ u p (-(gradFun g f p)) = _
    rw [map_neg]
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  have h := gradientRicciSoliton_weightedLaplacian_scalar hs p
  change weightedLaplacian g (-f) R p = _ at h
  rw [weightedLaplacian_apply, show gradFun g (⇑(-f)) p = -gradFun g f p from
    Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) p), map_neg, neg_apply,
    sub_neg_eq_add, g.symm p (gradFun g f p) (gradFun g R p), inner_gradFun] at h
  have hd := (eval R).inv (show R (γ 0) ≠ 0 by rwa [hγ])
  refine ⟨γ,hγ, hd.congr_deriv ?_, (eval f).congr_deriv ?_⟩
  · rw [hγ]
    change ΔG g R p + mvfderiv I₄ R p (gradFun g f p) = _ at h
    change _ = -(ΔG g R p / R p ^ 2 + 2 * (_ / R p ^ 2))
    have hR : R p ≠ 0 := hp
    field_simp [hR]
    linarith only [h]
  · exact congrArg Neg.neg (inner_gradFun g f p (gradFun g f p)).symm

end BryantBlueprint
