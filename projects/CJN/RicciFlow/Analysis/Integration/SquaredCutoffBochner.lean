/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Integration.CutoffBochner
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Operator.GradientEnergySupport
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! The squared-cutoff Bochner inequality retains the full signed Ricci energy. -/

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

/-- Squaring the cutoff controls its gradient cross term without division by
the cutoff, while keeping the complete corrected Hessian-Ricci energy. -/
theorem integral_squaredCutoff_correctedJetEnergy_le
    (g : SmoothRiemannianMetric I M) {w ψ : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ)
    (hc : HasCompactSupport ψ) (κ : ℝ) :
    (∫ x, ψ x ^ 2 * correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x)
      ∂riemannianVolumeMeasure I M g) ≤
      2 * (∫ x, ψ x ^ 2 * (laplacian (LeviCivita g) g w x) ^ 2
        ∂riemannianVolumeMeasure I M g) +
      (∫ x, (ψ x * laplacian (LeviCivita g) g ψ x) * normGradSqFun g w x
        ∂riemannianVolumeMeasure I M g) +
      2 * (∫ x, normGradSqFun g ψ x * normGradSqFun g w x
        ∂riemannianVolumeMeasure I M g) +
      2 * κ * (∫ x, ψ x ^ 2 * normGradSqFun g w x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let L := laplacian (LeviCivita g) g w
  let G := normGradSqFun g w
  have hL := contMDiff_laplacian_leviCivita g hw
  have hG := normGradSqFun_contMDiff g hw
  have hGψ := normGradSqFun_contMDiff g hψ
  have hLψ := contMDiff_laplacian_leviCivita g hψ
  have hc₂ : HasCompactSupport (fun x => ψ x ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    apply subset_tsupport ψ
    intro hz
    apply hx
    change ψ x ^ 2 = 0
    rw [hz]
    norm_num
  have hFi : Integrable (fun x => ψ x ^ 2 * L x ^ 2) μ :=
    ((hψ.continuous.pow 2).mul (hL.continuous.pow 2)).integrable_of_hasCompactSupport hc₂.mul_right
  have hAi : Integrable (fun x => (ψ x * laplacian (LeviCivita g) g ψ x) * G x) μ :=
    ((hψ.continuous.mul hLψ.continuous).mul hG.continuous).integrable_of_hasCompactSupport
      hc.mul_right.mul_right
  have hBi : Integrable (fun x => normGradSqFun g ψ x * G x) μ :=
    (hGψ.continuous.mul hG.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hc).mul_right
  have hCi := integrable_mul_inner_grad_compact_test g hw hL (hψ.pow 2) hc₂
  have hgrad (x : M) : gradFun g (fun y => ψ y ^ 2) x = (2 * ψ x) • gradFun g ψ x := by
    simpa only [pow_two, gradient_eq_gradFun] using
      gradientFun_mul_self g (hψ.mdifferentiable (by simp) x)
  have hcross : (∫ x, L x * g.inner x (gradFun g w x) (gradFun g (fun y => ψ y ^ 2) x) ∂μ) ≤
      (∫ x, ψ x ^ 2 * L x ^ 2 ∂μ) + ∫ x, normGradSqFun g ψ x * G x ∂μ := by
    rw [← integral_add hFi hBi]
    apply integral_mono hCi (hFi.add hBi)
    intro x
    change L x * g.inner x (gradFun g w x) (gradFun g (fun y => ψ y ^ 2) x) ≤
      ψ x ^ 2 * L x ^ 2 + normGradSqFun g ψ x * G x
    rw [hgrad, map_smul, smul_eq_mul]
    have hcs := g.metric_inner_cauchy_schwarz_sq x (gradFun g w x) (gradFun g ψ x)
    have hy := sq_nonneg (ψ x * L x - g.inner x (gradFun g w x) (gradFun g ψ x))
    dsimp only [G, normGradSqFun]
    nlinarith only [hcs, hy]
  have hlap (x : M) : laplacian (LeviCivita g) g (fun y => ψ y ^ 2) x =
      2 * (ψ x * laplacian (LeviCivita g) g ψ x) + 2 * normGradSqFun g ψ x := by
    have hp := laplacian_mul_at (LeviCivita g) g
      (Eventually.of_forall (hψ.mdifferentiable (by simp)))
      (Eventually.of_forall (hψ.mdifferentiable (by simp)))
      (gradientFun_mdiffAt g hψ x) (gradientFun_mdiffAt g hψ x)
    simpa only [pow_two, gradient_eq_gradFun, normGradSqFun, two_mul] using hp
  have hLapInt : (∫ x, laplacian (LeviCivita g) g (fun y => ψ y ^ 2) x * G x ∂μ) =
      2 * (∫ x, (ψ x * laplacian (LeviCivita g) g ψ x) * G x ∂μ) +
      2 * (∫ x, normGradSqFun g ψ x * G x ∂μ) := by
    calc
      _ = ∫ x, 2 * ((ψ x * laplacian (LeviCivita g) g ψ x) * G x) +
          2 * (normGradSqFun g ψ x * G x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hlap]
        ring
      _ = _ := by
        rw [integral_add (hAi.const_mul 2) (hBi.const_mul 2),
          integral_const_mul, integral_const_mul]
  have hid := integral_cutoff_correctedJetEnergy_eq g hw (hψ.pow 2) hc₂ κ
  change (∫ x, ψ x ^ 2 * correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x) ∂μ) =
    (1 / 2 : ℝ) * (∫ x, laplacian (LeviCivita g) g (fun y => ψ y ^ 2) x * G x ∂μ) +
    (∫ x, ψ x ^ 2 * L x ^ 2 ∂μ) +
    (∫ x, L x * g.inner x (gradFun g w x) (gradFun g (fun y => ψ y ^ 2) x) ∂μ) +
    2 * κ * (∫ x, ψ x ^ 2 * G x ∂μ) at hid
  rw [hLapInt] at hid
  dsimp only [μ, G, L] at hid hcross
  linarith only [hid, hcross]

end RicciFlow.Analysis.Integration
