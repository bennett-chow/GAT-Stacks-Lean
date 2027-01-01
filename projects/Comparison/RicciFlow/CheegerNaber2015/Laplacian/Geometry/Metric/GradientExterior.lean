/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.ExteriorBounds
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientBounds
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.Dual

/-! Exterior products of actual differentials with the Riemannian cotangent norm. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Finset
open Geometry.Operator
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The differential has the same metric norm as the gradient. -/
theorem norm_mfderiv_eq_sqrt_inner_gradFun
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let df : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x
    ‖df‖ = Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hdual : InnerProductSpace.toDualMap ℝ (TangentSpace I x) (gradFun g f x) =
      mfderiv I 𝓘(ℝ, ℝ) f x := by
    ext v
    exact inner_gradFun g f x v
  dsimp only
  rw [← hdual, (InnerProductSpace.toDualMap ℝ (TangentSpace I x)).norm_map]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The cotangent inner product of actual differentials is the metric inner
product of their gradients. -/
theorem inner_mfderiv_eq_inner_gradFun
    (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    let df : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x
    let dh : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) h x
    inner ℝ df dh = g.inner x (gradFun g f x) (gradFun g h x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  have hdual (F : M → ℝ) : InnerProductSpace.toDualMap ℝ (TangentSpace I x) (gradFun g F x) =
      mfderiv I 𝓘(ℝ, ℝ) F x := by
    ext v
    exact inner_gradFun g F x v
  dsimp only
  rw [← hdual f, ← hdual h, LinearIsometry.inner_map_map]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Hadamard bounds the canonical metric exterior product of the actual
differentials by the product of the actual gradient norms. -/
theorem norm_exterior_mfderiv_le_prod_sqrt_inner_gradFun
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    let du : Fin k → TangentSpace I x →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ, ℝ) (u i) x
    ‖exteriorPower.ιMulti ℝ k du‖ ≤
      ∏ i, Real.sqrt (g.inner x (gradFun g (u i) x) (gradFun g (u i) x)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  let du : Fin k → TangentSpace I x →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ, ℝ) (u i) x
  have h := exteriorPower.norm_ιMulti_le_prod_norm du
  exact h.trans_eq (prod_congr rfl fun i _ => norm_mfderiv_eq_sqrt_inner_gradFun g (u i) x)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The squared norm of the actual cotangent exterior product is precisely
the determinant of the actual gradient Gram matrix. -/
theorem norm_exterior_mfderiv_sq_eq_det_gram
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    let du : Fin k → TangentSpace I x →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ, ℝ) (u i) x
    ‖exteriorPower.ιMulti ℝ k du‖ ^ 2 =
      Matrix.det (Matrix.of fun i j : Fin k =>
        g.inner x (gradFun g (u i) x) (gradFun g (u j) x)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  let du : Fin k → TangentSpace I x →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ, ℝ) (u i) x
  have h := exteriorPower.inner_ιMulti_self du
  rw [real_inner_self_eq_norm_sq] at h
  apply h.trans
  congr 1
  ext i j
  exact inner_mfderiv_eq_inner_gradFun g (u i) (u j) x
end DifferentialGeometry
