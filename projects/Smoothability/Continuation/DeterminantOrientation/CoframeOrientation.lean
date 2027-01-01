import Continuation.DeterminantOrientation.SpinOrientation
import Continuation.DeterminantOrientation.Donor.MetricCoframeBasis
import Continuation.SpinCCompatibility.CoframeCompatibility

/-! The actual induced coframe has the original Spin lift orientation. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff
open IndexTheory.Index
namespace Smoothability.SpinSpinCCompatibility
local notation "V4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Transport of a genuine projected frame retains its defining orientation. -/
theorem projectedFrameAt_orientation (p : s.TotalSpace) (x : M) (hp : p.proj = x) :
    Orientation.map (Fin 4) (s.projectedFrameAt p x hp).toLinearEquiv
      (Pi.basisFun ℝ (Fin 4)).orientation = s.orientation x := by
  subst x
  exact (s.frameProjection p).map_orientation

/-- The donor basis is literally the original oriented principal-frame basis. -/
theorem metricCoframeBasis_eq_projectedFrameBasis (a x : M) (hx : x ∈ c.cover a) :
    metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis s.metric
      (metricCoframe c a x) =
    (Pi.basisFun ℝ (Fin 4)).map
      (s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x
        (c.localSection_proj a ⟨x, hx⟩)).toLinearEquiv := by
  apply DFunLike.ext
  intro i
  change ((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm
    (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x
        (c.localSection_proj a ⟨x, hx⟩) (Pi.basisFun ℝ (Fin 4) i)
  rw [EuclideanSpace.basisFun_apply, metricCoframe_symm_single c a x hx,
    c.frameColumn_on a i x hx, Pi.basisFun_apply]

/-- The coframe is positive for the same pointwise orientation carried by the Spin lift. -/
theorem metricCoframeBasis_orientation (a x : M) (hx : x ∈ c.cover a) :
    (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis s.metric
      (metricCoframe c a x)).orientation = s.manifoldOrientation.orientation x := by
  rw [metricCoframeBasis_eq_projectedFrameBasis c a x hx, Module.Basis.orientation_map]
  exact projectedFrameAt_orientation
    (c.localSection a ⟨x, hx⟩) x (c.localSection_proj a ⟨x, hx⟩)

end Smoothability.SpinSpinCCompatibility
