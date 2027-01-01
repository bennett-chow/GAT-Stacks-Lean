/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.CompleteLaplacian
import RicciFlow.Analysis.Integration.Integral.CutoffTail
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # Absolute Laplacian tails from first-order complete cutoffs -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Integration.ByParts
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The absolute Laplacian tail is bounded by a first-order flux and the tail
of a lower majorant. The balls use one fixed complete reference metric. -/
theorem integral_abs_laplacian_tail_le
    (q g : SmoothRiemannianMetric I M) (hq : RiemannianMetricComplete q)
    (hg : RiemannianMetricComplete g) (o : M) {Λ r : ℝ} (hΛ : 0 < Λ) (hr : 0 < r)
    (hmetric : ∀ x v, q.inner x v v ≤ Λ * g.inner x v v)
    {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hv : Integrable v (riemannianVolumeMeasure I M g)) (hv0 : ∀ x, 0 ≤ v x)
    (hlower : ∀ x, -v x ≤ laplacian (LeviCivita g) g u x)
    (hui : Integrable (fun x =>
      Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x)))
      (riemannianVolumeMeasure I M g)) :
    (∫ x in (riemannianClosedBallOf q o (2 * r))ᶜ,
      |laplacian (LeviCivita g) g u x| ∂riemannianVolumeMeasure I M g) ≤
      Real.sqrt Λ * r⁻¹ *
        (∫ x, Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x))
          ∂riemannianVolumeMeasure I M g) +
        2 * ∫ x in (riemannianClosedBallOf q o r)ᶜ, v x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨hi, hz, _⟩ := integrable_laplacian_and_integral_eq_zero g hg o hu hv hv0 hlower hui
  obtain ⟨χ, hχ, hχi, hχs, hχc, hχl, hχg⟩ :=
    RicciFlow.Geometry.Metric.exists_complete_reference_ball_cutoff q hq o hr
  have hgrad (x : M) : g.inner x (gradientFun g χ x) (gradientFun g χ x) ≤
      (Real.sqrt Λ * r⁻¹) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hΛ.le]
    exact hχg g Λ hΛ hmetric x
  have hf := abs_integral_cutoff_laplacian_le g (by positivity : 0 ≤ Real.sqrt Λ * r⁻¹)
    hχl hχc (fun x => (hχ x).1) hu hgrad hui
  apply Integral.integral_complement_abs_le_of_cutoff hi hv hv0 hlower
    (Sobolev.continuous_of_chart_locallyLipschitz hχl).aestronglyMeasurable hχ
    (hq.closedEBall_isCompact o r).measurableSet
    (hq.closedEBall_isCompact o (2 * r)).measurableSet _ _ hz hf.2
  · intro x hx
    apply hχi
    exact ENNReal.toReal_le_of_le_ofReal hr.le hx
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hs => hx (hχs hs))

end RicciFlow.Analysis.Integration.ByParts
