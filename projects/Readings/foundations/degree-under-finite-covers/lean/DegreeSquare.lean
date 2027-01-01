/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)

Save this file beside lakefile.toml in DifferentialGeometry revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f and run: lake lean DegreeSquare.lean
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CollapseFundamentalClass

open DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace RicciFlow.Book.Degree

universe u

/-- The degree of a composite is the product of the degrees of the two maps. -/
theorem degree_comp {X Y Z : OrientedThreeStage.{u}}
    [ConnectedSpace Y.Carrier] [ConnectedSpace Z.Carrier]
    (f : C(X.Carrier, Y.Carrier)) (g : C(Y.Carrier, Z.Carrier)) :
    orientedDegree X.orientation Z.orientation (g.comp f) =
      orientedDegree Y.orientation Z.orientation g *
        orientedDegree X.orientation Y.orientation f := by
  apply (orientedDegree_eq_iff _ _ _ _).mpr
  have hcomp := congrArg (fun m => m (fundamentalClass X.orientation))
    (integralSingularHomologyMap_comp 3 f g)
  change integralHomologyMap 3 (g.comp f) (fundamentalClass X.orientation) =
    integralHomologyMap 3 g (integralHomologyMap 3 f (fundamentalClass X.orientation)) at hcomp
  rw [hcomp, orientedDegree_spec X.orientation Y.orientation f,
    map_zsmul, orientedDegree_spec Y.orientation Z.orientation g, smul_smul, mul_comm]

/-- Degrees along the two paths around a commutative square agree. -/
-- BEGIN READER degree_square
theorem degree_square {X Z X' Z' : OrientedThreeStage.{u}}
    [ConnectedSpace X.Carrier] [ConnectedSpace Z.Carrier] [ConnectedSpace Z'.Carrier]
    (pX : C(X'.Carrier, X.Carrier)) (pZ : C(Z'.Carrier, Z.Carrier))
    (f : C(X.Carrier, Z.Carrier)) (F : C(X'.Carrier, Z'.Carrier))
    (lift_eq : pZ.comp F = f.comp pX) :
    orientedDegree Z'.orientation Z.orientation pZ *
      orientedDegree X'.orientation Z'.orientation F =
      orientedDegree X.orientation Z.orientation f *
        orientedDegree X'.orientation X.orientation pX := by
  rw [← degree_comp F pZ, lift_eq, degree_comp pX f]
-- END READER degree_square

/-- Following a retained component preserves the degree of a map into its parent. -/
-- BEGIN READER degree_on_child
theorem degree_on_child {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} {G : GeometricCutoffRecord H i parameters}
    {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)
    {P : OrientedThreeStage.{u}} (a : C(P.Carrier, (G.Parent c).Carrier)) :
    let : ConnectedSpace (G.Parent c).Carrier :=
      (H.stage i.castSucc).component_connected (G.transition.childParent c)
    let : ConnectedSpace (G.Child c).Carrier := (H.stage i.succ).component_connected c
    orientedDegree P.orientation (G.Child c).orientation (K.canonicalWholeParentMap.comp a) =
      orientedDegree P.orientation (G.Parent c).orientation a := by
  let : ConnectedSpace (G.Parent c).Carrier :=
    (H.stage i.castSucc).component_connected (G.transition.childParent c)
  let : ConnectedSpace (G.Child c).Carrier := (H.stage i.succ).component_connected c
  exact (degree_comp a K.canonicalWholeParentMap).trans
    ((congrArg (fun d : ℤ => d * orientedDegree P.orientation (G.Parent c).orientation a)
      K.rfs_whole_parent_map_orientedDegree).trans (one_mul _))
-- END READER degree_on_child

end RicciFlow.Book.Degree
