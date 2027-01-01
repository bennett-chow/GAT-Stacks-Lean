import IndexTheory.Integration.VolumeFormNaturality
import IndexTheory.Integration.TopFormDensity
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Orientation
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.ConnectedComponents
import DifferentialGeometry.Tensor.Exterior.Pullback

/-!
# The actual metric and volume of a smooth domain

Use the existing `SmoothBoundaryAtlas` on the literal subtype `K`. Its inclusion
has a bijective derivative even at the boundary. Pull back the ambient metric
and reuse the existing transported orientation; volume and scalar density then
agree under that same inclusion. No abstract domain package or arbitrary metric
is introduced.
-/

open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {n : ℕ} [NeZero n] {K : Set M} (C : SmoothBoundaryAtlas I n K)

/-- The ambient metric restricted by the actual differential of the domain inclusion. -/
def inducedMetric (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    SmoothRiemannianMetric (𝓡∂ n) K := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  exact g.pullback (Subtype.val : K → M) C.contMDiff_subtype_val
    (fun x => (C.mfderiv_subtypeVal_bijective x).injective)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem inducedMetric_inner (g : SmoothRiemannianMetric I M) (x : K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ v w, (C.inducedMetric g).inner x v w =
      g.inner x.val (mfderiv (𝓡∂ n) I (Subtype.val : K → M) x v)
        (mfderiv (𝓡∂ n) I (Subtype.val : K → M) x w) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro v w
  rfl

/-- Ambient oriented volume restricts to the induced volume, including at
boundary points in the smooth manifold-with-boundary tangent space. -/
theorem volumeFormAt_inclusion (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (x : K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    (IndexTheory.metricVolumeFormAt g o x.val).compContinuousLinearMap
        (mfderiv (𝓡∂ n) I (Subtype.val : K → M) x) =
      IndexTheory.metricVolumeFormAt (C.inducedMetric g) (C.orientation o) x := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  exact IndexTheory.metricVolumeFormAt_map (C.inducedMetric g) g (C.orientation o) o
    x x.val (C.inclusionDifferentialEquiv x) (fun _ _ => rfl)
    (C.orientation_map_inclusion o x)

theorem volumeForm_inclusion [Nontrivial E] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    DifferentialForm.pullback (Subtype.val : K → M) C.contMDiff_subtype_val
        (IndexTheory.metricVolumeForm g o) =
      IndexTheory.metricVolumeForm (C.inducedMetric g) (C.orientation o) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialForm.pullback_apply, IndexTheory.metricVolumeForm_apply,
    IndexTheory.metricVolumeForm_apply]
  exact C.volumeFormAt_inclusion g o x

/-- The scalar density on the actual domain is the ambient density evaluated
at its inclusion, with the induced metric and induced orientation. -/
theorem topFormDensity_inclusion [Nontrivial E] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (α : DifferentialForm I M n) (x : K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    IndexTheory.topFormDensity (C.inducedMetric g) (C.orientation o)
        (DifferentialForm.pullback (Subtype.val : K → M) C.contMDiff_subtype_val α) x =
      IndexTheory.topFormDensity g o α x.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  apply congrFun (IndexTheory.topFormDensity_unique (C.inducedMetric g) (C.orientation o)
    _ (fun y : K => IndexTheory.topFormDensity g o α y.val) _) x
  intro y
  rw [DifferentialForm.pullback_apply, IndexTheory.eq_topFormDensity_smul,
    ← C.volumeFormAt_inclusion g o y]
  ext v
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
