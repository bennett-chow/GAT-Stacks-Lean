/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.GreenCompactTest
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Weighted Green identities with genuine compact tests on noncompact manifolds. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Integration
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The cross term with the gradient of a compact smooth test is genuinely integrable. -/
theorem integrable_mul_inner_grad_compact_test (g : SmoothRiemannianMetric I M)
    {w L φ : M → ℝ} (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    (hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ L) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun x => L x * g.inner x (gradFun g w x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g) := by
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hcont : Continuous (fun x => L x * g.inner x (gradFun g w x) (gradFun g φ x)) :=
    hL.continuous.mul (TangentBundle.continuous_g_inner_of_smooth_sections g
      (gradG g ⟨w, hw⟩) (gradG g ⟨φ, hφ⟩))
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  apply support_gradFun_subset g φ
  intro hz
  change gradFun g φ x = (0 : TangentSpace I x) at hz
  apply hx
  change L x * g.inner x (gradFun g w x) (gradFun g φ x) = 0
  simp only [hz, map_zero, mul_zero]

/-- Integration by parts for a smooth weight times the gradient pairing.
Compact support is required only of the test weight. -/
theorem integral_mul_inner_grad_eq (g : SmoothRiemannianMetric I M)
    {w L φ : M → ℝ} (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    (hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ L) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hc : HasCompactSupport φ) :
    (∫ x, φ x * g.inner x (gradFun g w x) (gradFun g L x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, (φ x * L x) * laplacian (LeviCivita g) g w x
        ∂riemannianVolumeMeasure I M g) -
      ∫ x, L x * g.inner x (gradFun g w x) (gradFun g φ x)
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hBi : Integrable (fun x => φ x * g.inner x (gradFun g w x) (gradFun g L x)) μ :=
    (hφ.continuous.mul (TangentBundle.continuous_g_inner_of_smooth_sections g
      (gradG g ⟨w, hw⟩) (gradG g ⟨L, hL⟩))).integrable_of_hasCompactSupport hc.mul_right
  have hCi := integrable_mul_inner_grad_compact_test g hw hL hφ hc
  have hgrad (x : M) : gradFun g (fun y => φ y * L y) x =
      φ x • gradFun g L x + L x • gradFun g φ x := by
    simpa only [gradient_eq_gradFun] using gradientFun_mul g
      (hφ.mdifferentiable (by simp) x) (hL.mdifferentiable (by simp) x)
  have hsum : (∫ x, g.inner x (gradFun g w x) (gradFun g (fun y => φ y * L y) x) ∂μ) =
      (∫ x, φ x * g.inner x (gradFun g w x) (gradFun g L x) ∂μ) +
      ∫ x, L x * g.inner x (gradFun g w x) (gradFun g φ x) ∂μ := by
    rw [← integral_add hBi hCi]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hgrad, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
  have hg := integral_inner_gradFun_eq_neg_integral_test_laplacian g hw (hφ.mul hL)
    hc.mul_right
  simp_rw [← laplacian_levi_eq g hw] at hg
  change (∫ x, g.inner x (gradFun g w x) (gradFun g (fun y => φ y * L y) x) ∂μ) = _ at hg
  rw [hsum] at hg
  dsimp only [μ, Pi.mul_apply] at hg
  linarith only [hg]

end RicciFlow.Analysis.Integration
