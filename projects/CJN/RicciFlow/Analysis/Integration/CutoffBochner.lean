/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Integration.PoissonGreen
import RicciFlow.Geometry.Operator.CorrectedBochner
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.GreenCentered

/-! The exact compact-cutoff Bochner identity for the complete corrected energy. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Integration
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integrated Bochner identity keeps the signed Ricci term, the actual
Laplacian forcing and both cutoff terms. Only the cutoff has compact support. -/
theorem integral_cutoff_correctedJetEnergy_eq
    (g : SmoothRiemannianMetric I M) {w φ : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hc : HasCompactSupport φ) (κ : ℝ) :
    (∫ x, φ x * correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x)
      ∂riemannianVolumeMeasure I M g) =
      (1 / 2 : ℝ) * (∫ x, laplacian (LeviCivita g) g φ x * normGradSqFun g w x
        ∂riemannianVolumeMeasure I M g) +
      (∫ x, φ x * (laplacian (LeviCivita g) g w x) ^ 2 ∂riemannianVolumeMeasure I M g) +
      (∫ x, laplacian (LeviCivita g) g w x * g.inner x (gradFun g w x) (gradFun g φ x)
        ∂riemannianVolumeMeasure I M g) +
      2 * κ * (∫ x, φ x * normGradSqFun g w x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let G := normGradSqFun g w
  let L := laplacian (LeviCivita g) g w
  let J := fun x => correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x)
  have hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G := normGradSqFun_contMDiff g hw
  have hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ L := contMDiff_laplacian_leviCivita g hw
  have hJ : Continuous J := by
    simpa only [zero_smul, sub_zero] using continuous_correctedHessianEnergy g 0 κ hw
  have hJi : Integrable (fun x => φ x * J x) μ :=
    (hφ.continuous.mul hJ).integrable_of_hasCompactSupport hc.mul_right
  have hGi : Integrable (fun x => φ x * G x) μ :=
    (hφ.continuous.mul hG.continuous).integrable_of_hasCompactSupport hc.mul_right
  have hBi : Integrable (fun x => φ x * g.inner x (gradFun g w x) (gradFun g L x)) μ :=
    (hφ.continuous.mul (TangentBundle.continuous_g_inner_of_smooth_sections g
      (gradG g ⟨w, hw⟩) (gradG g ⟨L, hL⟩))).integrable_of_hasCompactSupport hc.mul_right
  have hbochner : (∫ x, φ x * laplacian (LeviCivita g) g G x ∂μ) =
      2 * (∫ x, φ x * J x ∂μ) +
      2 * (∫ x, φ x * g.inner x (gradFun g w x) (gradFun g L x) ∂μ) -
      (4 * κ) * (∫ x, φ x * G x ∂μ) := by
    calc
      _ = ∫ x, 2 * (φ x * J x) +
          2 * (φ x * g.inner x (gradFun g w x) (gradFun g L x)) -
          (4 * κ) * (φ x * G x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hb := laplacian_normGradSq_eq_correctedJetEnergy g hw κ x
        change laplacian (LeviCivita g) g G x = 2 * J x +
          2 * g.inner x (gradFun g w x) (gradFun g L x) - 4 * κ * G x at hb
        rw [hb]
        ring
      _ = _ := by
        have hsumI : Integrable (fun x => 2 * (φ x * J x) +
            2 * (φ x * g.inner x (gradFun g w x) (gradFun g L x))) μ :=
          (hJi.const_mul 2).add (hBi.const_mul 2)
        rw [integral_sub hsumI (hGi.const_mul (4 * κ)),
          integral_add (hJi.const_mul 2) (hBi.const_mul 2), integral_const_mul,
          integral_const_mul, integral_const_mul]
  have hgreen := integral_mul_inner_grad_eq g hw hL hφ hc
  have hforce : (∫ x, (φ x * L x) * L x ∂μ) = ∫ x, φ x * L x ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  change (∫ x, φ x * g.inner x (gradFun g w x) (gradFun g L x) ∂μ) =
    -(∫ x, (φ x * L x) * L x ∂μ) -
    ∫ x, L x * g.inner x (gradFun g w x) (gradFun g φ x) ∂μ at hgreen
  rw [hforce] at hgreen
  have hswap := integral_test_laplacian_eq_integral_laplacian_test_sub_const g hG hφ hc 0
  simp only [sub_zero] at hswap
  simp_rw [← laplacian_levi_eq g hG, ← laplacian_levi_eq g hφ] at hswap
  dsimp only [μ, G, L, J] at hbochner hgreen hswap
  linarith only [hbochner, hgreen, hswap]

end RicciFlow.Analysis.Integration
