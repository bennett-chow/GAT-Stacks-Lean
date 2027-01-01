import IndexTheory.Geometry.UnitSphereBundle
import IndexTheory.Integration.SmoothDomainMetric
import IndexTheory.Integration.BoundaryVolumeForm
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # The actual outward unit normal as an ambient sphere-bundle map -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ} {K : Set M}
local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

/-- The outward normal of the induced domain metric, pushed through the actual
domain inclusion differential, is a smooth map into the ambient unit bundle. -/
def outwardUnitNormalMap (C : SmoothBoundaryAtlas I (n+1) K)
    (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    C^∞⟮HasSmoothBoundary.boundaryModel (𝓡∂ (n+1)),
      BoundaryManifold (𝓡∂ (n+1)) K; SModel, MetricUnitTangent g⟯ := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let f : BoundaryManifold (𝓡∂ (n+1)) K → MetricUnitTangent g := fun x =>
    ⟨⟨x.val.val,mfderiv (𝓡∂ (n+1)) I (Subtype.val : K → M) x.val
      (outwardNormal (C.inducedMetric g) x)⟩, by
        change g.inner x.val.val _ _ = 1
        rw [← C.inducedMetric_inner]
        exact outwardNormal_norm_one (C.inducedMetric g) x⟩
  refine ⟨f,(MetricUnitTangent.contMDiff_iff g f).mpr ?_⟩
  exact (C.contMDiff_subtype_val.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (outwardNormal_contMDiff (C.inducedMetric g))

@[simp]
theorem base_outwardUnitNormalMap (C : SmoothBoundaryAtlas I (n+1) K)
    (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ x : BoundaryManifold (𝓡∂ (n+1)) K,
      MetricUnitTangent.base (C.outwardUnitNormalMap g x) = x.val.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x
  rfl

/-- The ambient vector is precisely the differential of the actual inclusion
applied to the domain's outward unit normal. -/
theorem vec_outwardUnitNormalMap (C : SmoothBoundaryAtlas I (n+1) K)
    (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ x : BoundaryManifold (𝓡∂ (n+1)) K,
      MetricUnitTangent.vec (C.outwardUnitNormalMap g x) =
        mfderiv (𝓡∂ (n+1)) I (Subtype.val : K → M) x.val
          (outwardNormal (C.inducedMetric g) x) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
