/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Bochner.Integral
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-! # Ricci lower bounds and the integrated Laplacian square -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrated Bochner and nonnegativity of the Hessian square control the
gradient energy by the Laplacian square under an actual Ricci lower bound. -/
theorem curvature_mul_integral_gradient_le_integral_laplacian_sq
    (g : SmoothRiemannianMetric I M) {κ : ℝ}
    (hRic : ∀ x : M, ∀ X : TangentSpace I x,
      κ * g.inner x X X ≤ ricciTensor g x X X)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    κ * (∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) ≤
      ∫ x, (ΔG g ⟨f, hf⟩ x) ^ 2 ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hG := (normGradSqFun_continuous g hf).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hR : Integrable (fun x => ricciTensor g x (gradFun g f x) (gradFun g f x)) μ :=
    (ricciTensor_pairing_contMDiff g (gradG g ⟨f, hf⟩).contMDiff
      (gradG g ⟨f, hf⟩).contMDiff).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hm := integral_mono (hG.const_mul κ) hR (fun x => by
    simpa only [normGradSqFun_def] using hRic x (gradFun g f x))
  rw [integral_const_mul] at hm
  have hp : 0 ≤ ∫ x, chartHessFrobeniusSq g f x ∂μ := by
    apply integral_nonneg
    intro x
    have he : normSq0S g x 2 (hessTensorAt g f x) = chartHessFrobeniusSq g f x := by
      rw [← hessianSec_eq_hessTensorAt g hf x]
      exact hessSec_normSq g hf x
    rw [← he]
    exact normSq0S_nonneg g x 2 _
  have hb := integral_hessian_sq_add_ricci_gradient_eq_laplacian_sq g hf
  change (∫ x, chartHessFrobeniusSq g f x ∂μ) +
    (∫ x, ricciTensor g x (gradFun g f x) (gradFun g f x) ∂μ) =
    ∫ x, (ΔG g ⟨f, hf⟩ x) ^ 2 ∂μ at hb
  change κ * (∫ x, normGradSqFun g f x ∂μ) ≤ ∫ x, (ΔG g ⟨f, hf⟩ x) ^ 2 ∂μ
  linarith only [hm, hp, hb]

end DifferentialGeometry.Geometry.Curvature

