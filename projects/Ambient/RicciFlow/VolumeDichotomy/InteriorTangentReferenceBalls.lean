/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.InteriorTangentSlices
import RicciFlow.VolumeDichotomy.TangentReferenceBalls
import RicciFlow.VolumeDichotomy.PublishedRegularSlice

/-! The reference-ball producer for actual selected tangent source slices.
The only input geometry is one genuine regular chart of the original flow. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
namespace SelectedInteriorTangentSlices
variable {h b : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {hfull : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩}
  {T : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
  (S : SelectedInteriorTangentSlices Q hfull hb z T scale)
  (hint : ∀ t, (closedLimitStrictPast Q hfull).IsIntrinsicAt t)

/-- Exact physical source times converge to the original pole time. -/
theorem physicalTime_tendsto :
    Tendsto (fun n => (S.physicalTime n : ℝ)) atTop (𝓝 b) := by
  simpa only [physicalTime,interiorRescaledPhysicalTime_coe] using S.physical_tendsto

/-- Every chosen source time is strictly below the original pole. -/
theorem physicalTime_lt (n : ℕ) : (S.physicalTime n : ℝ) < b := by
  rw [physicalTime,interiorRescaledPhysicalTime_coe]
  have := div_neg_of_neg_of_pos S.negative (sq_scale_pos (c := scale (S.subseq n)))
  linarith

/-- The actual regular-chart map into each original source model, completed
by a constant map only at the finite or otherwise exceptional unused indices. -/
def referenceMap (A : InteriorReferenceChart Q hfull hb) (n : ℕ) :
    A.chart.Carrier → (S.original hint n).model.M := by
  classical
  exact if ht : (S.physicalTime n : ℝ) ∈ A.chart.openTimes then
    A.chart.toSliceManifold ht A.dimension
  else fun _ => (S.original hint n).model.basepoint

/-- The actual center chosen inside each original source model. -/
def referenceCenter (A : InteriorReferenceChart Q hfull hb) (n : ℕ) :
    (S.original hint n).model.M := S.referenceMap hint A n A.center

-- Normalize the propositionally equal native clock domains while matching
-- dependent conditional chart maps; this changes elaboration only.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Uniform positive mass and volume of a fixed-radius original reference
ball, proved solely from one native regular chart and original full support. -/
theorem exists_reference_balls (A : InteriorReferenceChart Q hfull hb) :
    ∃ radius β v : ℝ, 0 < radius ∧ 0 < β ∧ 0 < v ∧
      (∀ᶠ i in atTop, β ≤
        ((closedLimitStrictPast Q hfull).kernel (S.physicalTime i) A.future
          (show S.physicalTime i ≤ A.future from by
            change (S.physicalTime i : ℝ) ≤ A.future
            exact (S.physicalTime_lt i).le.trans
              (A.right_gt.trans (A.later_gt.trans A.future_gt)).le) A.pole).real
          (Metric.ball ((S.original hint i).identify (S.referenceCenter hint A i)) radius)) ∧
      (∀ᶠ i in atTop, ENNReal.ofReal v ≤
        riemannianVolumeMeasure (𝓡 4) (S.original hint i).model.M
          (S.original hint i).model.metric
          (riemannianBallOf (S.original hint i).model.metric
            (S.referenceCenter hint A i) radius)) := by
  classical
  have he : ∀ᶠ i in atTop, (S.physicalTime i : ℝ) ∈ A.chart.openTimes := by
    filter_upwards [S.physicalTime_tendsto.eventually
      (Ioo_mem_nhds A.left_lt (A.right_gt.trans A.later_gt))] with i hi
    refine ⟨A.window ⟨hi.1.le,hi.2.le⟩,?_⟩
    apply mem_nhdsWithin_of_mem_nhds
    exact mem_of_superset (Ioo_mem_nhds hi.1 hi.2)
      (fun t ht => A.window ⟨ht.1.le,ht.2.le⟩)
  have hlocal : ∀ᶠ i in atTop,
      IsLocalDiffeomorph (𝓡 A.chart.dim) (𝓡 4) ∞ (S.referenceMap hint A i) := by
    filter_upwards [he] with i hi
    rw [referenceMap,dite_eq_left hi]
    exact A.chart.isLocalDiffeomorph_toSliceManifold hi A.dimension
  have hinj : ∀ᶠ i in atTop, Function.Injective (S.referenceMap hint A i) := by
    filter_upwards [he] with i hi
    rw [referenceMap,dite_eq_left hi]
    exact A.chart.injective_toSliceManifold hi A.dimension
  have hmet : ∀ᶠ i in atTop, ∀ x (v w : TangentSpace (𝓡 A.chart.dim) x),
      (S.original hint i).model.metric.inner (S.referenceMap hint A i x)
        (mfderiv (𝓡 A.chart.dim) (𝓡 4) (S.referenceMap hint A i) x v)
        (mfderiv (𝓡 A.chart.dim) (𝓡 4) (S.referenceMap hint A i) x w) =
        (A.chart.metric (S.physicalTime i)).inner x v w := by
    filter_upwards [he] with i hi
    rw [referenceMap,dite_eq_left hi]
    exact A.chart.inner_sliceMetric_toSliceManifold hi A.dimension
  have hid : ∀ᶠ i in atTop, ∃ hi : (S.physicalTime i : ℝ) ∈ A.chart.times,
      ∀ x, (S.original hint i).identify (S.referenceMap hint A i x) =
        A.chart.slice ⟨S.physicalTime i,hi⟩ x := by
    filter_upwards [he] with i hi
    refine ⟨hi.1,?_⟩
    rw [referenceMap,dite_eq_left hi]
    intro x
    rfl
  exact exists_eventually_reference_balls (closedLimitStrictPast Q hfull) A.future A.pole
    A.chart A.left_lt A.right_gt A.later_gt A.future_gt A.window A.center
    A.kernel_full_support S.physicalTime S.physicalTime_tendsto
    (fun i => (S.physicalTime_lt i).le.trans
      (A.right_gt.trans (A.later_gt.trans A.future_gt)).le)
    (S.original hint) (S.referenceMap hint A) hlocal hinj hmet hid

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
