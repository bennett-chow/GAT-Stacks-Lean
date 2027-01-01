/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExterior
import DifferentialGeometry.Geometry.Operator.Scaling

/-! Actual original wedge norms under simultaneous metric and coordinate scaling. -/
noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Bundle Manifold
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Scaling the original metric by c and the original scalar coordinates by
sqrt(c) preserves the actual differential-wedge norm, also at rank loss. -/
theorem norm_exterior_mfderiv_simultaneous_scaling
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    {k : ℕ} (u : Fin k → M → ℝ) (x : M)
    (hu : ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x) :
    let q (h : SmoothRiemannianMetric I M) (v : Fin k → M → ℝ) :=
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (v a) x)‖;
    q (scaleMetric c hc g) (fun a => Real.sqrt c • u a) = q g u := by
  let g' := scaleMetric c hc g
  have hgrad (a : Fin k) :
      gradFun g' (Real.sqrt c • u a) x = c⁻¹ • (Real.sqrt c • gradFun g (u a) x) := by
    rw [show gradFun g' (Real.sqrt c • u a) x =
      c⁻¹ • gradFun g (Real.sqrt c • u a) x from
        gradientFun_scale c hc g (Real.sqrt c • u a) x,
      Geometry.Operator.gradFun_const_smul g (Real.sqrt c) (hu a)]
  have hinner (a b : Fin k) :
      g'.inner x (gradFun g' (Real.sqrt c • u a) x)
        (gradFun g' (Real.sqrt c • u b) x) =
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x) := by
    rw [hgrad, hgrad]
    change (scaleMetric c hc g).inner x _ _ = _
    rw [scaleMetric_inner]
    simp only [map_smul, smul_apply, smul_eq_mul]
    calc
      _ = (c⁻¹ * (Real.sqrt c) ^ 2) *
          g.inner x (gradFun g (u a) x) (gradFun g (u b) x) := by
        field_simp
      _ = _ := by rw [Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne', one_mul]
  have hs := norm_exterior_mfderiv_sq_eq_det_gram
    g' (fun a => Real.sqrt c • u a) x
  have ho := norm_exterior_mfderiv_sq_eq_det_gram g u x
  have hdet : Matrix.det (Matrix.of fun a b : Fin k =>
      g'.inner x (gradFun g' (Real.sqrt c • u a) x)
        (gradFun g' (Real.sqrt c • u b) x)) =
      Matrix.det (Matrix.of fun a b : Fin k =>
        g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) := by
    simp only [hinner]
  dsimp only at hs ho ⊢
  rw [hdet] at hs
  apply (sq_eq_sq₀ ?_ ?_).1 (hs.trans ho.symm)
  · let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g'.toRiemannianMetric⟩
    let : NormedSpace ℝ (TangentSpace I x) := inferInstance
    let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    exact norm_nonneg _
  · let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : NormedSpace ℝ (TangentSpace I x) := inferInstance
    let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    exact norm_nonneg _
end DifferentialGeometry
