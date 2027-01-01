/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SmoothTestBound
import RicciFlow.MeasureTheory.Transport.QuadraticTestBound
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Analysis.Elliptic.HarmonicRigidity

/-! The primal quadratic transport distance of an explicit Riemannian metric,
and the sharp gradient test estimate on a closed connected manifold. -/

noncomputable section
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Geometry

section Basic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RegularSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The quadratic coupling distance for the specified metric, using its
original manifold topology and Borel probability measures. -/
def riemannianWassersteinTwo (g : SmoothRiemannianMetric I M)
    (μ ν : ProbabilityMeasure M) : ℝ≥0∞ :=
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  ProbabilityMeasure.wassersteinTwo μ ν

/-- Symmetry follows by interchanging the two marginals of every coupling. -/
theorem riemannianWassersteinTwo_comm [SecondCountableTopology M]
    (g : SmoothRiemannianMetric I M)
    (μ ν : ProbabilityMeasure M) :
    riemannianWassersteinTwo g μ ν = riemannianWassersteinTwo g ν μ := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  exact ProbabilityMeasure.wassersteinTwo_comm μ ν

/-- Its square is exactly the infimum of the actual squared Riemannian
distance integrals over all couplings. -/
theorem riemannianWassersteinTwo_sq (g : SmoothRiemannianMetric I M)
    (μ ν : ProbabilityMeasure M) :
    riemannianWassersteinTwo g μ ν ^ 2 =
      ⨅ π : ProbabilityMeasure.Coupling μ ν,
        ∫⁻ p, riemannianEDistOf g p.1 p.2 ^ 2 ∂(π.joint : Measure (M × M)) := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  exact ProbabilityMeasure.wassersteinTwo_sq μ ν

/-- Compactness makes the Riemannian quadratic transport distance finite. -/
theorem riemannianWassersteinTwo_ne_top [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (μ ν : ProbabilityMeasure M) :
    riemannianWassersteinTwo g μ ν ≠ ⊤ := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  exact ProbabilityMeasure.wassersteinTwo_ne_top μ ν

/-- A deterministic transport bounds the squared distance by its integrated
squared Riemannian displacement. -/
theorem riemannianWassersteinTwo_map_toReal_sq_le [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (μ : ProbabilityMeasure M)
    (T : M → M) (hT : Measurable T) :
    (riemannianWassersteinTwo g μ (μ.map T)).toReal ^ 2 ≤
      ∫ x, (riemannianEDistOf g x (T x)).toReal ^ 2 ∂(μ : Measure M) := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  change (ProbabilityMeasure.wassersteinTwo μ (μ.map T)).toReal ^ 2 ≤
    ∫ x, (edist x (T x)).toReal ^ 2 ∂(μ : Measure M)
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
    ProbabilityMeasure.wassersteinTwo_map_toReal_sq_le μ T hT

end Basic

section Smooth

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every smooth test function has a quadratic transport bound whose leading
coefficient is its actual gradient energy in the first measure. One remainder
constant works for all pairs of probability measures. -/
theorem exists_gradient_test_bound_riemannianWassersteinTwo
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ν : ProbabilityMeasure M,
      |(∫ y, f y ∂(ν : Measure M)) - ∫ x, f x ∂(μ : Measure M)| ≤
        Real.sqrt (∫ x, g.inner x (gradFun g f x) (gradFun g f x) ∂(μ : Measure M)) *
          (riemannianWassersteinTwo g μ ν).toReal +
        C * (riemannianWassersteinTwo g μ ν).toReal ^ 2 := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  obtain ⟨C, hC, hb⟩ := exists_smooth_test_quadratic_bound g f
  refine ⟨C, hC, fun μ ν => ?_⟩
  let a (x : M) := Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))
  have ha : Continuous a :=
    (Analysis.Laplacian.continuous_inner_gradFun_self g f).sqrt
  have ha0 (x : M) : 0 ≤ a x := Real.sqrt_nonneg _
  have hab (x y : M) : |f y - f x| ≤ a x * dist x y + C * dist x y ^ 2 := by
    have hh : |f y - f x| ≤ a x * (edist x y).toReal +
        C * (edist x y).toReal ^ 2 := hb x y
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hh
  have h := ProbabilityMeasure.abs_integral_sub_le_wassersteinTwo_of_quadratic_bound
    μ ν f a f.contMDiff.continuous ha ha0 hC hab
  have ha2 (x : M) : a x ^ 2 = g.inner x (gradFun g f x) (gradFun g f x) :=
    Real.sq_sqrt (metric_inner_self_nonneg g x _)
  simpa only [ha2, riemannianWassersteinTwo] using h

end Smooth
end RicciFlow.Geometry
