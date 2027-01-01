/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SublinearLaplacianGradientLimit
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientIntegrability

/-! Sublinear almost-harmonic functions have vanishing local normalized gradient energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Canonical conditional-volume lower integrals of the original gradient energy
vanish under sublinear growth and vanishing conditional L1 Laplacian error.
Local smoothness supplies actual integrability in both conversions. -/
theorem tendsto_lintegral_cond_gradient_zero_of_sublinear_laplacian_defect
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, BoundarylessManifold I (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (q : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hqzero : Tendsto q atTop (𝓝 0))
    (A : ℝ → ℝ) (hA : ∀ R, 0 < R → 0 ≤ A R)
    (hsub : Tendsto (fun R => A R / R) atTop (𝓝 0))
    (f : ∀ i, M i → ℝ)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      (∃ y : M i, 8 * R ≤ (riemannianEDistOf (g i) (o i) y).toReal) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (36 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (8 * R)) ∧
      ∀ x ∈ riemannianBallOf (g i) (o i) (8 * R), |f i x| ≤ A R) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ R : ℝ, 0 < R → Tendsto (fun i =>
      ∫⁻ x, ENNReal.ofReal |laplacian (LeviCivita (g i)) (g i) (f i) x|
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) (4 * R)])
          atTop (𝓝 0)) →
    ∀ r : ℝ, 0 < r → Tendsto (fun i =>
      ∫⁻ x, ENNReal.ofReal (normGradSqFun (g i) (f i) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
          atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hLap r hr
  let μ (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  have hLapReal (R : ℝ) (hR : 0 < R) : Tendsto (fun i =>
      (∫ x in riemannianBallOf (g i) (o i) (4 * R),
        |laplacian (LeviCivita (g i)) (g i) (f i) x| ∂μ i) /
          (μ i).real (riemannianBallOf (g i) (o i) (4 * R))) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hLap R hR)
    simp only [ENNReal.toReal_zero] at ht
    apply ht.congr'
    filter_upwards [hgeom R hR] with i hi
    let : IsFiniteMeasureOnCompacts (μ i) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
    let B := riemannianBallOf (g i) (o i) (4 * R)
    let K := riemannianClosedBallOf (g i) (o i) (4 * R)
    let U := riemannianBallOf (g i) (o i) (8 * R)
    have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
    have hKU : K ⊆ U := by
      intro x hx
      exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (show 0 < 8 * R by positivity)).mpr
        (by linarith))
    have hBK : B ⊆ K := by
      intro x hx
      exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal (4 * R) from hx).le
    have hint : IntegrableOn (fun x => |laplacian (LeviCivita (g i)) (g i) (f i) x|) B (μ i) := by
      have hc := (contMDiffOn_laplacian_leviCivita (g i) hU hi.2.2.1).continuousOn.abs.mono hKU
      exact (hc.integrableOn_compact ((hg i).closedEBall_isCompact _ _)).mono_set hBK
    have hic : Integrable (fun x => |laplacian (LeviCivita (g i)) (g i) (f i) x|) (μ i)[|B] := by
      simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hint.to_average
    have heq := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => abs_nonneg (laplacian (LeviCivita (g i)) (g i) (f i) x))
      hic.aestronglyMeasurable
    have hmean : (∫ x, |laplacian (LeviCivita (g i)) (g i) (f i) x| ∂(μ i)[|B]) =
        (∫ x in B, |laplacian (LeviCivita (g i)) (g i) (f i) x| ∂μ i) / (μ i).real B := by
      simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
        smul_eq_mul, Measure.real, div_eq_mul_inv, mul_comm]
    rw [hmean] at heq
    exact heq.symm
  obtain ⟨hint, hreal⟩ :=
    tendsto_normalized_gradient_energy_zero_of_sublinear_laplacian_defect
      M g hg o hn q hq hqzero A hA hsub f hgeom hLapReal r hr
  have hcond : Tendsto (fun i => ∫ x, normGradSqFun (g i) (f i) x
      ∂(μ i)[|riemannianBallOf (g i) (o i) r]) atTop (𝓝 0) := by
    simpa only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul, Measure.real, div_eq_mul_inv, mul_comm] using hreal
  have hout := ENNReal.tendsto_ofReal hcond
  simp only [ENNReal.ofReal_zero] at hout
  apply hout.congr'
  filter_upwards [hint] with i hi
  have hic : Integrable (normGradSqFun (g i) (f i))
      (μ i)[|riemannianBallOf (g i) (o i) r] := by
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  exact ofReal_integral_eq_lintegral_ofReal hic
    (Eventually.of_forall (normGradSqFun_nonneg (g i) (f i)))
end DifferentialGeometry
