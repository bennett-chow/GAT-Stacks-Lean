import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Topological preliminaries

Closed, simply connected smooth 3-manifolds, and the target statement
"is diffeomorphic to the 3-sphere".

Everything here is a *placeholder API*: the definitions are chosen so the
final theorem can be stated now and the internals filled in later.
-/

namespace PCLean

/-- The standard unit 3-sphere sitting inside `EuclideanSpace ℝ (Fin 4)`. -/
abbrev Sphere3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A closed manifold: compact, with no boundary. In Mathlib, `M` being a
`ChartedSpace` over a model *without* corners together with `CompactSpace M`
is the working notion of "closed" we use here. -/
class ClosedManifold3 (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] : Prop where
  compact : CompactSpace M
  connected : ConnectedSpace M
  t2 : T2Space M

/-- `M` is simply connected: path connected with trivial fundamental group.
Mathlib provides `SimplyConnectedSpace`. -/
abbrev IsSimplyConnected (M : Type*) [TopologicalSpace M] : Prop :=
  SimplyConnectedSpace M

end PCLean
