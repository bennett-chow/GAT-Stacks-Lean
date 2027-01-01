/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPointedLocalSolitonCoordinates
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # Time-dependent scalar tests in the local moving chart

The clock and spatial drift are separate in the chain rule. No completeness
of the original metric or gradient is assumed.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.LocalSoliton
open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem hasDerivAt_scalar_curve
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {v : N → ℝ} {γ : ℝ → N} {t : ℝ}
    (hv : MDifferentiableAt I 𝓘(ℝ) v (γ t))
    (V : TangentSpace I (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight V)) :
    HasDerivAt (fun r => v (γ r)) (mvfderiv I v (γ t) V) t := by
  have h : HasFDerivAt (fun r => v (γ r))
      ((mfderiv I 𝓘(ℝ) v (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight V)) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hv.hasMFDerivAt.comp t hγ)
  have heq : (mfderiv I 𝓘(ℝ) v (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight V) =
      (ContinuousLinearMap.toSpanSingleton ℝ (mvfderiv I v (γ t) V) : ℝ →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro r
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self]
    change NormedSpace.fromTangentSpace (v (γ t))
      ((mfderiv I 𝓘(ℝ) v (γ t)) (r • V)) = r • mvfderiv I v (γ t) V
    rw [map_smul]
    rfl
  exact hasDerivAt_iff_hasFDerivAt.mpr (h.congr_fderiv heq)

namespace LocalGradientPatch
variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {p : M}
  (P : LocalGradientPatch g f p)

/-- Chain rule with an arbitrary differentiable scalar clock and the actual
positive-gradient spatial velocity of the same canonical chart. -/
theorem timeDependent_hasDerivAt
    (u : ℝ → M → ℝ) {a : ℝ → ℝ} {a' b t : ℝ}
    (ha : HasDerivAt a a' t)
    (ht : t ∈ Metric.ball (-1 : ℝ) P.δ) (x : P.U)
    (hu : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => u q.1 q.2) (a t, P.flow t x))
    (hb : HasDerivAt (fun r => u r (P.flow t x)) b (a t)) :
    HasDerivAt (fun r => u (a r) (P.flow r x))
      (b * a' + (-t)⁻¹ * g.inner (P.flow t x)
        (gradFun g (u (a t)) (P.flow t x)) (gradFun g f (P.flow t x))) t := by
  let V : TangentSpace (𝓘(ℝ, ℝ).prod I) (a t, P.flow t x) :=
    (a', (-t)⁻¹ • gradFun g f (P.flow t x))
  have hc := ha.hasFDerivAt.hasMFDerivAt.prodMk (P.gradientFlowODE ht x)
  have hc' : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ, ℝ).prod I)
      (fun r => (a r, P.flow r x)) t ((1 : ℝ →L[ℝ] ℝ).smulRight V) := by
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ a').prod
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((-t)⁻¹ • gradFun g f (P.flow t x))) =
        ((1 : ℝ →L[ℝ] ℝ).smulRight (a', (-t)⁻¹ • gradFun g f (P.flow t x))) := by
      apply ContinuousLinearMap.ext
      intro r
      change (r * a', r • ((-t)⁻¹ • gradFun g f (P.flow t x))) =
        (r * a', r • ((-t)⁻¹ • gradFun g f (P.flow t x)))
      rfl
    exact hc.congr_mfderiv heq
  have hd := hasDerivAt_scalar_curve (I := 𝓘(ℝ, ℝ).prod I)
    (hu.mdifferentiableAt (by simp)) V hc'
  apply hd.congr_deriv
  have hs := mfderiv_prod_eq_add_apply (v := V) (hu.mdifferentiableAt (by simp))
  change NormedSpace.fromTangentSpace _ ((mfderiv _ _ _ _) V) = _
  rw [hs, map_add]
  change mvfderiv 𝓘(ℝ) (fun r => u r (P.flow t x)) (a t)
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (a t)).symm a') +
    mvfderiv I (u (a t)) (P.flow t x) ((-t)⁻¹ • gradFun g f (P.flow t x)) = _
  have htime : mvfderiv 𝓘(ℝ) (fun r => u r (P.flow t x)) (a t)
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (a t)).symm a') = b * a' := by
    rw [mvfderiv_model_apply_eq_fderiv, hb.hasFDerivAt.fderiv]
    change a' * b = b * a'
    ring
  rw [htime, map_smul]
  rw [← inner_gradientFun, gradientFun_eq_gradFun]
  rfl

end LocalGradientPatch
end RicciFlow.VolumeDichotomy.LocalSoliton
