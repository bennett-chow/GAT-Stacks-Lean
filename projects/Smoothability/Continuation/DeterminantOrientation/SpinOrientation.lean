import Continuation.DeterminantOrientation.Donor.ManifoldOrientation
import Smoothability.Topology.ActualTangentSpinLift
import TauCeti.Topology.VectorBundle.Orientation.Basic

/-! The original tangent Spin orientation, expressed in the literal DG carrier. -/
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The same fiber orientations as the original Spin lift, with the donor's
local-chart continuity condition derived from pinned TauCeti. -/
def manifoldOrientation (s : TangentSpinLift I M) :
    DifferentialGeometry.ManifoldOrientation I M 4 where
  dimension_eq := s.modelRank
  orientation := s.orientation
  locally_constant p x hx := by
    let t := trivializationAt F (TangentSpace I) p
    have hrank : Fintype.card (Fin 4) = Module.finrank ℝ F := by
      simpa only [Fintype.card_fin] using s.modelRank.symm
    have hconst := s.orientation.eventually_mapOrientation_eq hrank t hx
    let S : Set M := {y | y ∈ t.baseSet ∧ ∀ hy : y ∈ t.baseSet,
      t.mapOrientation (Fin 4) hy (s.orientation y) =
        t.mapOrientation (Fin 4) hx (s.orientation x)}
    have hS : S ∈ 𝓝 x := by
      filter_upwards [t.open_baseSet.mem_nhds hx, hconst] with y hy hcy
      exact ⟨hy, hcy⟩
    obtain ⟨U, hUS, hUopen, hxU⟩ := mem_nhds_iff.mp hS
    refine ⟨U, hUopen, hxU, fun y hy => (hUS hy).1, ?_⟩
    intro y hy
    exact (hUS hy).2 ((hUS hy).1)

/-- The adapter changes no pointwise orientation. -/
@[simp] theorem manifoldOrientation_orientation (s : TangentSpinLift I M) (x : M) :
    s.manifoldOrientation.orientation x = s.orientation x := rfl

end Smoothability.TangentSpinLift
