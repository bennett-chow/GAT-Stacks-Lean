/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicGlobalMetricGlue
import DifferentialGeometry.Geometry.Metric.Construction.OpenExtension
import DifferentialGeometry.Geometry.Metric.ModelChange
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! # Gluing metrics given on the actual open chart images

The final metric retains every local coefficient exactly. Native local
extension is used only to express open-subtype metrics on ambient domains;
its auxiliary choices disappear from the stated identities.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- Compatible metrics on the literal open chart subtypes give one global
metric retaining all physical coefficients. No completeness is used. -/
theorem exists_metric_of_compatible_open_subtypes
    (U : ι → TopologicalSpace.Opens M) (g : ∀ i, SmoothRiemannianMetric I (U i))
    (cover : ∀ x : M, ∃ i, x ∈ U i)
    (compatible : ∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j),
      ∀ v w : TangentSpace I x, (g i).inner ⟨x, hi⟩ v w = (g j).inner ⟨x, hj⟩ v w) :
    ∃ G : SmoothRiemannianMetric I M,
      ∀ i (x : M) (hi : x ∈ U i), ∀ v w : TangentSpace I x,
        G.inner x v w = (g i).inner ⟨x, hi⟩ v w := by
  classical
  let e := toEuclidean (E := E)
  obtain ⟨hilbertMetric⟩ := DifferentialGeometry.Geometry.nonempty_smoothRiemannianMetric
    (I := I.transContinuousLinearEquiv e) (M := M)
  let background : SmoothRiemannianMetric I M :=
    Diffeomorph.pullbackMetricCross hilbertMetric
      (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e)
  choose index member using cover
  have extend (x : M) : ∃ (G : SmoothRiemannianMetric I M)
      (V : TopologicalSpace.Opens M), x ∈ V ∧ ∃ into : (V : Set M) ⊆ U (index x),
        ∀ (y : M) (hy : y ∈ V), ∀ v w : TangentSpace I y,
          G.inner y v w = (g (index x)).inner ⟨y, into hy⟩ v w := by
    obtain ⟨G, V, contains, into, agree, _⟩ :=
      exists_smooth_metric_agrees_on_neighborhood_of_is_compact
        background (U (index x)) (g (index x)) isCompact_singleton
        (singleton_subset_iff.mpr (member x))
    exact ⟨G, V, contains (mem_singleton x), into, agree⟩
  choose localMetric V point into agree using extend
  have agreement (x y : M) (z : M) (hx : z ∈ V x) (hy : z ∈ V y)
      (v w : TangentSpace I z) : (localMetric x).inner z v w =
        (localMetric y).inner z v w :=
    (agree x z hx v w).trans
      ((compatible (index x) (index y) z (into x hx) (into y hy) v w).trans
        (agree y z hy v w).symm)
  let forms (x : M) : SmoothRiemannianMetricOn (I := I) (V x : Set M) :=
    .ofMetric (localMetric x) (V x)
  let G := characteristicMetricOfCompatibleDomains V forms
    (fun x => ⟨x, point x⟩) agreement
  refine ⟨G, ?_⟩
  intro i x hx v w
  exact (characteristicMetricOfCompatibleDomains_inner V forms
    (fun x => ⟨x, point x⟩) agreement x x (point x) v w).trans
    ((agree x x (point x) v w).trans
      (compatible (index x) i x (into x (point x)) hx v w))

end RicciFlow.VolumeDichotomy
