import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalComponentClassification
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardClassification

/-!
# A whole incoming component at a singular time

With Lean 4.35.0-rc3, run `lake lean WholeComponent.lean` in
DifferentialGeometry revision bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
The terminal metric lives on the open set of points with local uniform
curvature control. A wholly disappearing component can still contain
regular points of high terminal scalar curvature.
-/

noncomputable section
open DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlowStacks.WholeComponent

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
  (g : G.TerminalLimitMetric)

/-- The same threshold works on all simply connected components of the stage. -/
-- BEGIN READER sphere_above_threshold
theorem sphere_above_threshold :
    ∃ L : ℝ, 0 < L ∧ ∀ c : ConnectedComponents P.Carrier,
      SimplyConnectedSpace (P.toClosedOrientedManifold.component c).Carrier →
      (∀ x : G.terminalRegularOpen, ConnectedComponents.mk x.val = c →
        L < metricScalarAt g.metric x) →
      Nonempty ((P.toClosedOrientedManifold.component c).Carrier
        ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) := by
  obtain ⟨L, hL, hclass⟩ := g.exists_component_poincareStandard_threshold G
  refine ⟨L, hL, ?_⟩
  intro c hconn hhigh
  let := hconn
  exact exists_diffeomorph_standardThreeSphere_of_isPoincareStandard (hclass c hhigh)
-- END READER sphere_above_threshold

/-- If the entire component loses regularity, the scalar test is empty. -/
-- BEGIN READER sphere_with_no_regular_points
theorem sphere_with_no_regular_points (g : G.TerminalLimitMetric) (c : ConnectedComponents P.Carrier)
    [SimplyConnectedSpace (P.toClosedOrientedManifold.component c).Carrier]
    (hdisappears : ∀ x : G.terminalRegularOpen, ConnectedComponents.mk x.val ≠ c) :
    Nonempty ((P.toClosedOrientedManifold.component c).Carrier
      ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) := by
  obtain ⟨_, _, hclass⟩ := sphere_above_threshold G g
  exact hclass c inferInstance fun x hx => (hdisappears x hx).elim
-- END READER sphere_with_no_regular_points

end RicciFlowStacks.WholeComponent
