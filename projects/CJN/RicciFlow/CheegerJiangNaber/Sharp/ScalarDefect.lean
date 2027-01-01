/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.SquaredDistanceDefect
import RicciFlow.Geometry.Operator.JetRegularity
import RicciFlow.CheegerJiangNaber.Sharp.Energies
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalPoincareL2

/-! The mean-adjusted scalar defect is controlled by full sharp energy through
the actual lower-Ricci Poincare inequality. The radius enlargement is explicit. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry.Operator

/-- The explicit imported normalized Poincare constant, including r². -/
def scalarDefectPoincareFactor (n : ℕ) (δ r : ℝ) : ℝ :=
  8 * r ^ 2 * ((2 : ℝ) ^ (n - 1) * Real.exp (δ * ((n - 1 : ℕ) : ℝ) * (2 * r))) *
    (hyperbolicRadialVolume δ (n - 1) (3 * r) / hyperbolicRadialVolume δ (n - 1) r)

/-- The Poincare factor is positive at every positive radius. -/
theorem scalarDefectPoincareFactor_pos (n : ℕ) {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) :
    0 < scalarDefectPoincareFactor n δ r := by
  have hratio := div_pos (hyperbolicRadialVolume_pos hδ (by positivity : 0 < 3 * r)
    (d := n - 1)) (hyperbolicRadialVolume_pos hδ hr (d := n - 1))
  unfold scalarDefectPoincareFactor
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On the inner ball, the mean-adjusted scalar defect has an L2 bound from
the full corrected energy and the gradient bound on the triple ball. Every
conditional integral is an actual normalized Riemannian average. -/
theorem average_scalarDefect_centered_sq_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {δ r G η : ℝ}
    (hδ : 0 ≤ δ) (hr : 0 < r) (hG : 0 ≤ G) (x : M)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hgrad : ∀ y ∈ riemannianBallOf g x (3 * r), normGradSqFun g h y ≤ G)
    (henergy : (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ h y
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (3 * r)]) ≤ η) :
    let μ := riemannianVolumeMeasure I M g
    let q := squaredDistanceDefect g h
    (∫ y, (q y - ∫ z, q z ∂μ[|riemannianBallOf g x r]) ^ 2 ∂μ[|riemannianBallOf g x r]) ≤
      4 * scalarDefectPoincareFactor (Module.finrank ℝ E) δ r * G * η := by
  let n := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  let ν := μ[|riemannianBallOf g x (3 * r)]
  let q := squaredDistanceDefect g h
  have hq := squaredDistanceDefect_smooth g hh
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hRicLocal : ricciBoundedBelowOn g (riemannianBallOf g x (3 * r))
      (((n - 1 : ℕ) : ℝ) * (-(δ ^ 2))) := by
    intro y _hy v
    simpa only [n, Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one,
      mul_neg, neg_mul] using hRic y v
  have hP := integral_cond_sub_ball_average_sq_le_gradient_sq g hg hn x hδ hr
    (ρ := 4 * r) (by linarith) hRicLocal (hq.of_le (by decide)).contMDiffOn
  have hi (f : M → ℝ) (hf : Continuous f) : Integrable f ν := by
    have hfi : IntegrableOn f (riemannianBallOf g x (3 * r)) μ :=
      (hf.continuousOn.integrableOn_compact (hg.closedEBall_isCompact x (3 * r))).mono_set
        (fun y hy => (show riemannianEDistOf g x y < ENNReal.ofReal (3 * r) from hy).le)
    simpa only [ν, ProbabilityTheory.cond, Measure.restrict_apply_univ] using hfi.to_average
  have hqi := hi (normGradSqFun g q) (normGradSqFun_contMDiff g hq).continuous
  have hEi := hi (sharpPoissonEnergy g n δ h)
    (continuous_correctedHessianEnergy g 2 (((n : ℝ) - 1) * δ ^ 2) hh)
  have hS : MeasurableSet (riemannianBallOf g x (3 * r)) :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet
  have hκ : 0 ≤ ((n : ℝ) - 1) * δ ^ 2 := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    positivity
  have hpoint (y : M) (hy : y ∈ riemannianBallOf g x (3 * r)) :
      normGradSqFun g q y ≤ (4 * G) * sharpPoissonEnergy g n δ h y := by
    have hH := normSq_le_correctedJetEnergy g hκ
      (by simpa only [neg_mul] using hRic) y
      (Geometry.Connection.hessTensorAt g h y - (2 : ℝ) • metricTensor0S g y)
      (gradFun g h y)
    change _ ≤ sharpPoissonEnergy g n δ h y at hH
    have h0 := Tensor0SBundle.normSq0S_nonneg g y 2
      (Geometry.Connection.hessTensorAt g h y - (2 : ℝ) • metricTensor0S g y)
    calc
      _ ≤ 4 * Tensor0SBundle.normSq0S g y 2
          (Geometry.Connection.hessTensorAt g h y - (2 : ℝ) • metricTensor0S g y) *
            normGradSqFun g h y := normGradSq_squaredDistanceDefect_le g hh y
      _ ≤ 4 * Tensor0SBundle.normSq0S g y 2
          (Geometry.Connection.hessTensorAt g h y - (2 : ℝ) • metricTensor0S g y) * G :=
        mul_le_mul_of_nonneg_left (hgrad y hy) (by positivity)
      _ ≤ (4 * G) * sharpPoissonEnergy g n δ h y := by
        have hb := mul_le_mul_of_nonneg_right hH (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hG)
        nlinarith only [hb]
  have hIg : (∫ y, normGradSqFun g q y ∂ν) ≤ (4 * G) * η := by
    have hm := integral_mono_ae hqi (hEi.const_mul (4 * G))
      (ProbabilityTheory.ae_cond_of_forall_mem hS hpoint)
    rw [integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left henergy (by positivity))
  have hfactor := (scalarDefectPoincareFactor_pos n hδ hr).le
  have hb := hP.trans (mul_le_mul_of_nonneg_left hIg hfactor)
  convert hb using 1
  unfold scalarDefectPoincareFactor
  ring

end CheegerJiangNaber
