/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.IntrinsicSobolevAE
import RicciFlow.Geometry.Measure.CompletedIntrinsicPacking
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Topology.MetricSpace.Completion

/-!
# Compact actual intrinsic completion and physical ball bounds

The native actual-volume recurrence feeds the existing dyadic-volume and
packing producers. The marking is the canonical inclusion into the actual
metric completion of g, not an assumed map to the algebraic target.
-/
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


/-- Almost-everywhere cutoffs and compact-core Sobolev produce compactness
and the uniform physical ball lower bound on the actual intrinsic completion. -/
theorem compact_intrinsic_completion_of_ae_core_sobolev [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)]
    {S q : ℝ} (hS : 0 < S) (hq : 1 < q)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k) ∧ HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun k => χ k x) atTop (𝓝 1))
    (hχE : Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x)
      (gradFun g (χ k) x) ∂riemannianVolumeMeasure I M g) atTop (𝓝 0))
    (hSob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
      Real.rpow (∫ x, Real.rpow |f x| (2 * q) ∂riemannianVolumeMeasure I M g)
        (1 / q) ≤ S * ((∫ x, g.inner x (gradFun g f x) (gradFun g f x)
          ∂riemannianVolumeMeasure I M g) +
          ∫ x, (f x) ^ 2 ∂riemannianVolumeMeasure I M g)) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    let : MeasurableSpace (UniformSpace.Completion M) := borel _
    let ν := MeasureTheory.Measure.map (fun x : M => (x : UniformSpace.Completion M))
      (riemannianVolumeMeasure I M g)
    CompactSpace (UniformSpace.Completion M) ∧
      ν univ = (riemannianVolumeMeasure I M g) univ ∧
      ∀ (y : UniformSpace.Completion M) (r : ℝ), 0 < r → r ≤ 1 →
        ENNReal.ofReal ((Real.rpow (5 * S) (-(q / (q - 1))) *
          Real.rpow 2 (-(2 * q / (q - 1) ^ 2))) * Real.rpow r (2 * q / (q - 1))) ≤
          ν (Metric.eball y (ENNReal.ofReal r)) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MeasurableSpace (UniformSpace.Completion M) := borel _
  let : BorelSpace (UniformSpace.Completion M) := ⟨rfl⟩
  let ι : M → UniformSpace.Completion M := fun x => x
  have hrec := fun p r hr hr1 =>
    intrinsic_ball_dyadic_recurrence_of_ae_core_sobolev g hS hq χ
      hχ hχb hχlim hχE hSob p (r := r) hr hr1
  have hdist : ∀ x z : M, edist (ι x) (ι z) = riemannianEDistOf g x z := by
    intro x z
    exact UniformSpace.Completion.edist_eq x z
  obtain ⟨hfinite, hmass, hlower⟩ := intrinsic_pushforward_ball_volume_lower
    g hS hq hrec ι (UniformSpace.Completion.continuous_coe M)
    UniformSpace.Completion.denseRange_coe hdist
  obtain ⟨_, _, _, hcompact⟩ := intrinsic_pushforward_packing g hS hq hrec
    ι (UniformSpace.Completion.continuous_coe M)
    UniformSpace.Completion.denseRange_coe hdist
  exact ⟨hcompact inferInstance, hmass, hlower⟩

end DifferentialGeometry.Geometry.Measure
