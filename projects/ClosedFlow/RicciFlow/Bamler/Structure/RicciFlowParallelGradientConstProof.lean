/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSliceContinuityProof
import RicciFlow.Geometry.RicciFlow
import RicciFlow.Geometry.Operator.Gradient.PairingTime
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

/-! # Parallel gradients are constant along a Ricci flow

Proof of `RicciFlowParallelGradientConstStatement` (Bamler III, arXiv:2009.03243v2, Theorem 15.50,
`[∂_t, ∇y∞_l] = 0`, line 5343).

* `leviCivita_gradFun_eq_zero_of_hess`: `∇²f = 0` makes `∇f` parallel, `∇_v ∇f = 0`
  (`hessFun_eq_cov_grad` and positivity of `g`).
* `ricciTensor_gradFun_eq_zero_of_hess`: then `Ric(∇f, w) = 0`. Every curvature term
  `R(Z, w)∇f = ∇_Z ∇_W ∇f - ∇_W ∇_Z ∇f - ∇_{[Z, W]} ∇f` vanishes since `∇∇f ≡ 0`, so the Ricci
  endomorphism `Z ↦ R(Z, w)∇f` is zero; `Ric` is symmetric.
* `ricciFlowParallelGradientConst`: for a fixed covector `α` at `p`,
  `α(∇^{g_σ} f) = g_σ^{-1}(df, α)` has `σ`-derivative `2 Ric_σ(∇^{g_σ} f, α^♯) = 0`
  (`hasDerivAt_inner0S_of_metric_variation_in_basis` with `∂_σ g = -2 Ric`), so it is constant on
  the open interval `J`; covectors separate points.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
universe u
namespace RicciFlow.Bamler.Structure

section Pointwise

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- A vanishing Hessian makes the gradient parallel: `∇_v ∇f = 0`. -/
theorem leviCivita_gradFun_eq_zero_of_hess (g : SmoothRiemannianMetric (𝓡 n) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hH : ∀ p, hessTensorAt g f p = 0) (b : M)
    (v : TangentSpace (𝓡 n) b) :
    (LeviCivita g).toFun (fun y => gradFun g f y) b v = 0 := by
  set X := (LeviCivita g).toFun (fun y => gradFun g f y) b v
  have h0 : g.inner b X X = 0 := by
    rw [← hessFun_eq_cov_grad g hf b v X, ← hessTensorAt_apply, hH b]
    rfl
  by_contra hX
  exact (g.pos b X hX).ne' h0

/-- A vanishing Hessian forces `Ric(∇f, w) = 0`. -/
theorem ricciTensor_gradFun_eq_zero_of_hess (g : SmoothRiemannianMetric (𝓡 n) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hH : ∀ p, hessTensorAt g f p = 0) (p : M)
    (w : TangentSpace (𝓡 n) p) :
    ricciTensor g p (gradFun g f p) w = 0 := by
  set G : Π b : M, TangentSpace (𝓡 n) b := fun y => gradFun g f y
  have hpar : ∀ b (v : TangentSpace (𝓡 n) b), (LeviCivita g).toFun G b v = 0 :=
    leviCivita_gradFun_eq_zero_of_hess g hf hH
  have hG : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% G) :=
    gradFun_contMDiff_total_section g hf
  have hcovA : ∀ Y : Π b : M, TangentSpace (𝓡 n) b, covApply (LeviCivita g) Y G = 0 := by
    intro Y
    funext b
    exact hpar b (Y b)
  have hEndo : ricciEndo g p w (G p) = 0 := by
    apply LinearMap.ext
    intro Z
    rw [ricciEndo_apply, LinearMap.zero_apply]
    have h := riemannOp_apply_smooth (LeviCivita g) (x := p)
      (smoothExtensionTangent_contMDiff p Z) (smoothExtensionTangent_contMDiff p w) hG
    simp only [smoothExtensionTangent_eq] at h
    rw [h, riemannSec_def, hcovA, hcovA, hpar, (LeviCivita g).zero]
    simp
  rw [ricciTensor_symm, ricciTensor_apply]
  change LinearMap.trace ℝ (TangentSpace (𝓡 n) p) (ricciEndo g p w (G p)) = 0
  rw [hEndo, map_zero]

end Pointwise

/-- **Parallel gradients are constant along a Ricci flow.** -/
theorem ricciFlowParallelGradientConst : RicciFlowParallelGradientConstStatement.{u} := by
  intro n M _ _ _ _ g J hJo hJ hRF f hf hH σ hσ σ' hσ' p
  set A : Tensor0SSpace 1 (𝓡 n) p := differential1FormFun (I := 𝓡 n) f p
  have hsharp (m : SmoothRiemannianMetric (𝓡 n) M) : cotangentSharp m p A = gradientFun m f p := by
    apply tangentFlatLinear_injective m p
    ext X
    change m.inner p (cotangentSharp m p A) X = m.inner p (gradientFun m f p) X
    rw [cotangentSharp_inner, cotangentToDual_apply]
    exact differential1FormFun_apply_eq_inner_gradientFun m f p X
  have hconst : ∀ α : Module.Dual ℝ (TangentSpace (𝓡 n) p),
      α (gradientFun (g σ) f p) = α (gradientFun (g σ') f p) := by
    intro α
    set B : Tensor0SSpace 1 (𝓡 n) p := dualToCotangent α
    have hval (m : SmoothRiemannianMetric (𝓡 n) M) :
        inner0S m p 1 A B = α (gradientFun m f p) := by
      rw [inner0S_one_eq_cotangent, cotangentInner_eq_sharp, hsharp, m.symm,
        cotangentSharp_inner, cotangentToDual_dualToCotangent]
    have hd : ∀ t ∈ J, HasDerivAt (fun r => α (gradientFun (g r) f p)) 0 t := by
      intro t ht
      have hti : t ∈ interior J := by rwa [hJo.interior_eq]
      have hg : ∀ X Y : TangentSpace (𝓡 n) p, HasDerivAt (fun r => (g r).inner p X Y)
          ((-2 : ℝ) * metricRicciAt (g t) p (fun a : Fin 2 => if a = 0 then X else Y)) t := by
        intro X Y
        have h2 := hRF.hasDerivAt hti p X Y
        rw [← metricRicciAt_apply_eq_ricciTensor] at h2
        exact h2
      have hbase := hasDerivAt_inner0S_of_metric_variation_in_basis g (metricRicciAt (g t) p)
        (fun _ => A) (fun _ => B) 0 0 (Module.finBasis ℝ (TangentSpace (𝓡 n) p)) hg
        (fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _)
      beta_reduce at hbase
      rw [metricVariationContract_one] at hbase
      have hric : metricRicciAt (g t) p (fun a : Fin 2 =>
          if a = 0 then cotangentSharp (g t) p A else cotangentSharp (g t) p B) = 0 := by
        change metricRicciAt (g t) p (vec2 (cotangentSharp (g t) p A) (cotangentSharp (g t) p B))
          = 0
        rw [metricRicciAt_apply_eq_ricciTensor, hsharp]
        exact ricciTensor_gradFun_eq_zero_of_hess (g t) hf (hH t ht) p _
      have hz1 : inner0S (g t) p 1 0 B = 0 := by
        rw [inner0S_one_eq_cotangent, cotangentInner_eq_sharp, ← cotangentSharpLinear_apply,
          map_zero]
        simp
      have hz2 : inner0S (g t) p 1 A 0 = 0 := by
        rw [inner0S_one_eq_cotangent, cotangentInner_eq_sharp,
          ← cotangentSharpLinear_apply (x := p) (α := 0), map_zero]
        simp
      rw [hric, hz1, hz2] at hbase
      simp only [mul_zero, add_zero] at hbase
      exact hbase.congr_of_eventuallyEq (Eventually.of_forall fun r => (hval (g r)).symm)
    exact hJo.is_const_of_deriv_eq_zero hJ.isPreconnected
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) hσ hσ'
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun α => ?_
  rw [map_sub, hconst α, sub_self]

end RicciFlow.Bamler.Structure
