/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Pullback.Euclidean
import DifferentialGeometry.Geometry.Metric.Pullback.Cross

/-! # Removing a positive metric scale from a global Euclidean identification -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A global Euclidean identification of a positive rescaling gives one for
the original metric by composing with the exact Euclidean dilation. -/
theorem exists_euclidean_diffeomorph_of_scaled_pullback
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (Phi : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E)
    (hPhi : Diffeomorph.pullbackMetricCross euclideanMetric Phi = scaleMetric c hc g) :
    ∃ Psi : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      Diffeomorph.pullbackMetricCross euclideanMetric Psi = g := by
  let d := Real.sqrt c⁻¹
  have hd : 0 < d := Real.sqrt_pos.2 (inv_pos.mpr hc)
  let A : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    (LinearEquiv.smulOfNeZero ℝ E d hd.ne').toContinuousLinearEquiv.toDiffeomorph
  refine ⟨Phi.trans A, ?_⟩
  rw [← Diffeomorph.pullbackMetricCross_trans,
    Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    Diffeomorph.pullbackMetric_euclidean_smul]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hi := congrArg (fun k : SmoothRiemannianMetric I M => k.inner x v w) hPhi
  simp only [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner] at hi ⊢
  rw [hi]
  have hd2 : d ^ 2 = c⁻¹ := Real.sq_sqrt (inv_pos.mpr hc).le
  rw [hd2, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

end RicciFlow.Geometry.Metric
