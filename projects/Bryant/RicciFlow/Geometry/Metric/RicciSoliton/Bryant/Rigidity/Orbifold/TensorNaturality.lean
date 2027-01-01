/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Exterior
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.HarmonicDivergence
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # Traces, norms, and Ricci in compatible local Riemannian coordinates -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold model ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]

/-- Transporting an orthonormal basis by the actual metric isometry gives invariance
of the metric trace and the squared pointwise norm for covariant two-tensors. -/
theorem trace_norm_of_linear_isometry (g : SmoothRiemannianMetric model M)
    (h : SmoothRiemannianMetric model N) {x : M} {y : N}
    (L : TangentSpace model x ≃L[ℝ] TangentSpace model y)
    (hg : ∀ v w, g.inner x v w = h.inner y (L v) (L w))
    (S : Tensor0SSpace 2 model x) (T : Tensor0SSpace 2 model y)
    (hst : ∀ v w, S (vec2 (I := model) v w) = T (vec2 (I := model) (L v) (L w))) :
    metricTracePair0SAt g S = metricTracePair0SAt h T ∧ normSq0S g x 2 S = normSq0S h y 2 T := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  let d := b.map L.toLinearEquiv
  have hd (i j) : h.inner y (d i) (d j) = if i = j then (1 : ℝ) else 0 :=
    (hg (b i) (b j)).symm.trans (hb i j)
  have hi := metricInverseInBasis_of_orthonormal g b hb
  have hj := metricInverseInBasis_of_orthonormal h d hd
  constructor
  · rw [metricTracePair0SAt_eq_sum_basis g b _ hi, metricTracePair0SAt_eq_sum_basis h d _ hj]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (_ * ·) (hst (b i) (b j))
  · rw [normSq0S_identity_eq_sum_sq g x 2 b hi, normSq0S_identity_eq_sum_sq h y 2 d hj]
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg (· ^ 2)
    have he (v : Fin 2 → TangentSpace model x) : S v = T (fun i => L (v i)) := by
      have h₁ : vec2 (I := model) (v 0) (v 1) = v := by funext i; fin_cases i <;> rfl
      have h₂ : vec2 (I := model) (L (v 0)) (L (v 1)) = fun i => L (v i) := by
        funext i; fin_cases i <;> rfl
      simpa only [h₁, h₂] using hst (v 0) (v 1)
    exact he fun i => b (k i)

variable [T2Space M] [T2Space N]

/-- Ricci naturality for a smooth local isometry on an open set, with no completeness
or global extension of the parametrization. -/
theorem ricci_of_local_isometry (g : SmoothRiemannianMetric model M)
    (h : SmoothRiemannianMetric model N) (F : M → N) (U : TopologicalSpace.Opens M)
    (hF : ∀ z ∈ U, IsLocalDiffeomorphAt model model ∞ F z)
    (hinner : ∀ z ∈ U, ∀ v w : TangentSpace model z, g.inner z v w =
      h.inner (F z) (mfderiv model model F z v) (mfderiv model model F z w))
    (x : M) (hx : x ∈ U) (v w : TangentSpace model x) :
    ricciTensor g x v w = ricciTensor h (F x) (mfderiv model model F x v)
      (mfderiv model model F x w) := by
  let J := (Subtype.val : U → M)
  let Ψ := F ∘ J
  have hJ := isLocalDiffeomorph_subtype_val (I := model) U
  have hΨ : IsLocalDiffeomorph model model ∞ Ψ := isLocalDiffeomorph_restrict_open U
    (fun z => hF z z.property)
  have hd (z : U) (a : TangentSpace model z) :
      mfderiv model model Ψ z a = mfderiv model model F z.val a := by
    change mfderiv model model (F ∘ Subtype.val) z a = _
    rw [mfderiv_comp z ((hF z.val z.property).mdifferentiableAt (by simp))
      ((hJ z).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
      mfderiv_subtype_val_apply]
  have he : localPullMetric h Ψ hΨ = localPullMetric g J hJ := by
    apply SmoothRiemannianMetric.ext_inner
    intro z a b
    rw [localPullMetric_inner, localPullMetric_inner, hd, hd]
    change _ = g.inner z.val (mfderiv model model Subtype.val z a)
      (mfderiv model model Subtype.val z b)
    rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
    exact (hinner z.val z.property a b).symm
  let z : U := ⟨x, hx⟩
  let v' : TangentSpace model z := v
  let w' : TangentSpace model z := w
  have H := congrArg (fun k => ricciTensor k z v' w') he
  change ricciTensor (localPullMetric h Ψ hΨ) z v' w' =
    ricciTensor (localPullMetric g J hJ) z v' w' at H
  rw [ricciTensor_localPull, ricciTensor_localPull, hd, hd] at H
  change _ = ricciTensor g x (mfderiv model model Subtype.val z v')
    (mfderiv model model Subtype.val z w') at H
  rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply] at H
  exact H.symm

end BryantOrbifold
