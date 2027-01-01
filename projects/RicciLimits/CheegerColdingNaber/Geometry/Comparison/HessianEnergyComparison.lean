/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.HessianIntegrability
import CheegerColdingNaber.MeasureTheory.ConditionalAverage

/-! Transfer genuine Hessian energies between actual nested volume normalizations. -/
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology ProbabilityTheory
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure Geometry.Operator Geometry.Connection Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A local Ricci lower bound transfers a genuine Hessian energy mean from a ball
to an intermediate set. Smoothness on a neighborhood of the closed ball supplies
integrability before the real-integral bound is used. -/
theorem integral_cond_hessian_le_hyperbolic_ratio
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {q r R : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} {U S : Set M} (hU : IsOpen U)
    (hbuffer : riemannianClosedBallOf g o R ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hrS : riemannianBallOf g o r ⊆ S) (hSR : S ⊆ riemannianBallOf g o R)
    {Hf : ℝ}
    (henergy : (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤ Hf) :
    (∫ x, normSq0S g x 2 (hessTensorAt g f x) ∂(riemannianVolumeMeasure I M g)[|S]) ≤
      (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) * Hf := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hsmall := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hlarge := riemannianBall_volume_ne_zero_ne_top g hg o (hr.trans_le hrR)
  have hS0 : μ S ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hsmall.1).trans_le (measure_mono hrS))
  have hSfin : μ S ≠ ⊤ := (measure_mono hSR).trans_lt (lt_top_iff_ne_top.mpr hlarge.2) |>.ne
  have hD : 0 ≤ hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r :=
    (div_pos (hyperbolicRadialVolume_pos hq (hr.trans_le hrR))
      (hyperbolicRadialVolume_pos hq hr)).le
  have hmass := (riemannianBallOf_volume_le_hyperbolic_ratio g hg o hq hr hrR hRic).trans
    (mul_le_mul' le_rfl (measure_mono hrS))
  have hint : Integrable (fun x => normSq0S g x 2 (hessTensorAt g f x))
      μ[|riemannianBallOf g o R] := by
    have hi := integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU
      (hg.closedEBall_isCompact o R) hbuffer
      (show riemannianBallOf g o R ⊆ riemannianClosedBallOf g o R from
        fun _ hx => (show riemannianEDistOf g o _ < ENNReal.ofReal R from hx).le) hf (μ := μ)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  exact ProbabilityTheory.integral_cond_le_of_mass_le hSR hS0 hSfin hlarge.2 hD hmass
    (fun x => normSq0S g x 2 (hessTensorAt g f x)) (fun x => normSq0S_nonneg g x 2 _)
    hint henergy
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
