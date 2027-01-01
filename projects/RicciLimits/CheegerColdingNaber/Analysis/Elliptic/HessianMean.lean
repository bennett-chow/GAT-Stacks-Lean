/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.RadialHessian
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.GradientIntegrability

/-! Normalized harmonic Hessian bounds from relative volume comparison. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Normalized Hessian energy is controlled by normalized gradient energy with
an explicit relative-volume factor, without an absolute volume lower bound. -/
theorem integral_cond_closedBall_hessian_le_of_harmonic
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (3 * R)))
    (hharm : ∀ x ∈ riemannianBallOf g o (3 * R), laplacian (LeviCivita g) g u x = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, normSq0S g x 2 (hessTensorAt g u x)
      ∂μ[|riemannianClosedBallOf g o (R / 2)]) ≤
      (16 / R ^ 2 + 8 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * R) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R / 2)) *
        (∫ x, normGradSqFun g u x ∂μ[|riemannianClosedBallOf g o R]) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let K := riemannianClosedBallOf g o R
  let A := riemannianClosedBallOf g o (R / 2)
  let B := riemannianBallOf g o (R / 2)
  let U := riemannianBallOf g o (3 * R)
  let κ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * R) /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R / 2)
  have hκ : 0 ≤ κ := by positivity
  have hV : 0 ≤ V := (div_pos (hyperbolicRadialVolume_pos hq (by positivity))
    (hyperbolicRadialVolume_pos hq (by positivity))).le
  have hK : IsCompact K := hg.closedEBall_isCompact _ _
  have hA : IsCompact A := hg.closedEBall_isCompact _ _
  have hAK : A ⊆ K := fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hBA : B ⊆ A := fun _ hx => (show riemannianEDistOf g o _ < ENNReal.ofReal (R / 2) from hx).le
  have hKU : K ⊆ U := fun _ hx => hx.trans_lt
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le |>.mpr (by linarith))
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hBmass : μ B ≠ 0 ∧ μ B ≠ ⊤ := riemannianBall_volume_ne_zero_ne_top g hg o (by positivity)
  have hA0 : μ A ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hBmass.1).trans_le (measure_mono hBA))
  have hK0 : μ K ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hA0).trans_le (measure_mono hAK))
  have hAr : (μ A).toReal ≠ 0 := (ENNReal.toReal_pos hA0 hA.measure_lt_top.ne).ne'
  have hKr : (μ K).toReal ≠ 0 := (ENNReal.toReal_pos hK0 hK.measure_lt_top.ne).ne'
  have hmass : μ K ≤ ENNReal.ofReal V * μ A :=
    (measure_mono hKU).trans ((riemannianBallOf_volume_le_hyperbolic_ratio g hg o hq
      (by positivity : 0 < R / 2) (by linarith : R / 2 ≤ 3 * R) hRic).trans
        (mul_le_mul_right (measure_mono hBA) _))
  have hratio : μ.real K / μ.real A ≤ V := by
    apply (div_le_iff₀ (ENNReal.toReal_pos hA0 hA.measure_lt_top.ne)).mpr
    have hh := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.measure_lt_top.ne) hmass
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hV] using hh
  have hb := integral_closedBall_hessian_energy_le_of_contMDiffOn_harmonic g o hR hκ hK
    hU hKU hu hharm (fun x hx v => by
      have hr := hRic x (hKU hx) v
      simpa only [κ, neg_mul_eq_mul_neg] using hr)
  have hmean (S : Set M) (f : M → ℝ) :
      (∫ x, f x ∂μ[|S]) = (μ S).toReal⁻¹ * ∫ x in S, f x ∂μ := by
    simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have hnorm : (∫ x, normSq0S g x 2 (hessTensorAt g u x) ∂μ[|A]) ≤
      μ.real K / μ.real A * (16 / R ^ 2 + 8 * κ) * (∫ x, normGradSqFun g u x ∂μ[|K]) := by
    simp only [hmean, Measure.real]
    calc
      _ ≤ (μ A).toReal⁻¹ * ((16 / R ^ 2 + 8 * κ) * ∫ x in K, normGradSqFun g u x ∂μ) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = _ := by field_simp
  have he0 : 0 ≤ ∫ x, normGradSqFun g u x ∂μ[|K] :=
    integral_nonneg fun x => normGradSqFun_nonneg g u x
  have hc0 : 0 ≤ 16 / R ^ 2 + 8 * κ := by positivity
  apply hnorm.trans
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio hc0) he0
  convert h using 1
  dsimp only [κ, V, K]
  ring

/-- A pointwise bound for the actual gradient energy yields a uniform normalized
Hessian bound. The required Lipschitz cutoff and relative-volume bound are derived. -/
theorem integral_cond_closedBall_hessian_le_of_gradient_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q B : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (3 * R)))
    (hharm : ∀ x ∈ riemannianBallOf g o (3 * R), laplacian (LeviCivita g) g u x = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (henergy : ∀ x ∈ riemannianClosedBallOf g o R, normGradSqFun g u x ≤ B) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, normSq0S g x 2 (hessTensorAt g u x)
      ∂μ[|riemannianClosedBallOf g o (R / 2)]) ≤
      (16 / R ^ 2 + 8 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * R) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R / 2)) * B := by
  let μ := riemannianVolumeMeasure I M g
  let K := riemannianClosedBallOf g o R
  let U := riemannianBallOf g o (3 * R)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := hg.closedEBall_isCompact _ _
  have hKU : K ⊆ U := fun _ hx => hx.trans_lt
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le |>.mpr (by linarith))
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hK0 : μ K ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hmass.1).trans_le
    (measure_mono (fun _ hx => (show riemannianEDistOf g o _ < ENNReal.ofReal R from hx).le)))
  let : IsProbabilityMeasure μ[|K] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hK0 hK.measure_lt_top.ne
  have he : Integrable (normGradSqFun g u) μ[|K] := by
    have hh := integrableOn_inner_gradFun_of_contMDiffOn g hU hK hKU (subset_refl _)
      (hu.of_le (by simp)) (hu.of_le (by simp)) (μ := μ)
    change Integrable (fun x => g.inner x (gradFun g u x) (gradFun g u x)) μ[|K]
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hh.to_average
  have heB : (∫ x, normGradSqFun g u x ∂μ[|K]) ≤ B := by
    calc
      _ ≤ ∫ _, B ∂μ[|K] := integral_mono_ae he (integrable_const B) (by
        filter_upwards [ProbabilityTheory.ae_cond_mem hK.measurableSet] with x hx
        exact henergy x hx)
      _ = B := by simp
  have hb := integral_cond_closedBall_hessian_le_of_harmonic g hg o hR hq hu hharm hRic
  apply hb.trans
  apply mul_le_mul_of_nonneg_left heB
  exact mul_nonneg (by positivity) (div_pos (hyperbolicRadialVolume_pos hq (by positivity))
    (hyperbolicRadialVolume_pos hq (by positivity))).le

end DifferentialGeometry
