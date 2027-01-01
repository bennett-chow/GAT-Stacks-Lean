/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric

/-! Pullback of actual covectors by tangent equivalences, with the
geometric metrics on both fibers kept explicit. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pullback of rank-one covariant tensors by an invertible tangent map.
It has the contravariant direction, from the target to the source fiber. -/
def covectorPullback {x y : M} (U : TangentSpace I x ≃L[ℝ] TangentSpace I y) :
    Tensor0SSpace 1 I y ≃L[ℝ] Tensor0SSpace 1 I x :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => a.compContinuousLinearMap (fun _ : Fin 1 => U.toContinuousLinearMap)
      invFun := fun a => a.compContinuousLinearMap
        (fun _ : Fin 1 => U.symm.toContinuousLinearMap)
      left_inv := by
        intro a
        apply cotangentToDualLinear_injective
        ext v
        change a (fun _ => U (U.symm v)) = a (fun _ => v)
        simp only [U.apply_symm_apply]
      right_inv := by
        intro a
        apply cotangentToDualLinear_injective
        ext v
        change a (fun _ => U.symm (U v)) = a (fun _ => v)
        simp only [U.symm_apply_apply]
      map_add' := by
        intro a b
        apply cotangentToDualLinear_injective
        ext v
        rfl
      map_smul' := by
        intro c a
        apply cotangentToDualLinear_injective
        ext v
        rfl }

/-- Pullback evaluates the original covector on the transported vector. -/
theorem covectorPullback_apply {x y : M}
    (U : TangentSpace I x ≃L[ℝ] TangentSpace I y)
    (a : Tensor0SSpace 1 I y) (v : TangentSpace I x) :
    covectorPullback U a (fun _ => v) = a (fun _ => U v) := rfl

/-- The inverse is pullback by the inverse tangent map. -/
theorem covectorPullback_symm {x y : M}
    (U : TangentSpace I x ≃L[ℝ] TangentSpace I y) :
    (covectorPullback U).symm = covectorPullback U.symm := by
  ext a v
  rfl

/-- Pullback by the identity is the identity on actual covectors. -/
theorem covectorPullback_refl (x : M) :
    covectorPullback (ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) =
      ContinuousLinearEquiv.refl ℝ (Tensor0SSpace 1 I x) := by
  ext a v
  rfl

/-- For a tangent isometry, raising a pulled-back covector transports
its raised vector by the inverse tangent map. -/
theorem cotangentSharp_covectorPullback (g h : SmoothRiemannianMetric I M)
    {x y : M} (U : TangentSpace I x ≃L[ℝ] TangentSpace I y)
    (hU : ∀ v w, h.inner y (U v) (U w) = g.inner x v w)
    (a : Tensor0SSpace 1 I y) :
    cotangentSharp g x (covectorPullback U a) = U.symm (cotangentSharp h y a) := by
  apply tangentFlatLinear_injective g x
  ext v
  change g.inner x (cotangentSharp g x (covectorPullback U a)) v = _
  rw [cotangentSharp_inner_eval, covectorPullback_apply]
  change _ = g.inner x (U.symm (cotangentSharp h y a)) v
  rw [← hU, U.apply_symm_apply, cotangentSharp_inner_eval]

/-- Pullback by a tangent isometry preserves the actual cotangent inner
products, without using the model-space norm as a geometric metric. -/
theorem inner0S_covectorPullback (g h : SmoothRiemannianMetric I M)
    {x y : M} (U : TangentSpace I x ≃L[ℝ] TangentSpace I y)
    (hU : ∀ v w, h.inner y (U v) (U w) = g.inner x v w)
    (a b : Tensor0SSpace 1 I y) :
    inner0S g x 1 (covectorPullback U a) (covectorPullback U b) =
      inner0S h y 1 a b := by
  rw [inner0S_one_eq_cotangent, inner0S_one_eq_cotangent,
    cotangentInner_eq_sharp, cotangentInner_eq_sharp,
    cotangentSharp_covectorPullback g h U hU,
    cotangentSharp_covectorPullback g h U hU, ← hU,
    U.apply_symm_apply, U.apply_symm_apply]

/-- The corresponding squared geometric norms are exactly equal. -/
theorem normSq0S_covectorPullback (g h : SmoothRiemannianMetric I M)
    {x y : M} (U : TangentSpace I x ≃L[ℝ] TangentSpace I y)
    (hU : ∀ v w, h.inner y (U v) (U w) = g.inner x v w)
    (a : Tensor0SSpace 1 I y) :
    normSq0S g x 1 (covectorPullback U a) = normSq0S h y 1 a := by
  rw [normSq0S_eq_inner, normSq0S_eq_inner, inner0S_covectorPullback g h U hU]

end RicciFlow.Geometry.Metric
