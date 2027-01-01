/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerBumps

/-! # Intrinsic tests on the original manifold -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pull the terminal distance back to the full measure regular open set.
The resulting functions are defined on the physical source carrier. -/
def nativeIntrinsicTestsContract (W : TopologicalSpace.Opens M)
    (h : SmoothRiemannianMetric I W) {X : Type*} [MetricSpace X]
    (ι : W → X) : Prop :=
  (∀ x y : W, edist (ι x) (ι y) ≤ riemannianEDistOf h x y) →
    ∃ (B : ℝ) (f : X → M → ℝ), 0 ≤ B ∧ ∀ x,
      (∀ y, |f x y| ≤ B) ∧ (∀ y : W, f x y = dist x (ι y)) ∧
      (∀ y : W, ContinuousAt (f x) y.val) ∧
      (∀ y z : W, edist (f x y) (f x z) ≤ riemannianEDistOf h y z) ∧
      ∀ μ : Measure M, (∀ᵐ y ∂μ, y ∈ (W : Set M)) → AEStronglyMeasurable (f x) μ

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Pull back distance from a fixed point and extend by zero on the
deleted set. Continuity is local at each regular vertex. -/
theorem native_intrinsic_tests (W : TopologicalSpace.Opens M)
    (h : SmoothRiemannianMetric I W) {X : Type*} [MetricSpace X] [CompactSpace X]
    (ι : W → X) : nativeIntrinsicTestsContract W h ι := by
  classical
  intro hi
  obtain ⟨B, hb⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  let f (x : X) (y : M) := if hy : y ∈ (W : Set M) then dist x (ι ⟨y, hy⟩) else 0
  have he (x : X) (y : W) : f x y = dist x (ι y) := dite_eq_left y.property
  have hι : Continuous ι := by
    apply continuous_iff_continuousAt.mpr
    intro y
    apply EMetric.tendsto_nhds.mpr
    intro ε hε
    have ht : Continuous (fun z : W => riemannianEDistOf h y z) :=
      continuous_riemannianEDist h y
    have hz : riemannianEDistOf h y y < ε := by rwa [riemannianEDistOf_self]
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hz)] with z hze
    rw [edist_comm]
    exact (hi y z).trans_lt hze
  refine ⟨max B 0, f, le_max_right _ _, fun x => ?_⟩
  have hc : ContinuousOn (f x) (W : Set M) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_const.dist hι).congr (fun y => (he x y).symm)
  refine ⟨?_, he x, fun y => hc.continuousAt (W.isOpen.mem_nhds y.property), ?_, ?_⟩
  · intro y
    unfold f
    split
    · rw [abs_of_nonneg dist_nonneg]
      exact (hb (mem_univ x) (mem_univ _)).trans (le_max_left _ _)
    rw [abs_zero]
    exact le_max_right _ _
  · intro y z
    rw [he, he]
    apply le_trans _ (hi y z)
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_dist_dist_le_right _ _ _)
  intro μ hm
  have ha := hc.aestronglyMeasurable (μ := μ) W.isOpen.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hm] at ha

end DifferentialGeometry.PDE.RicciFlow
end
