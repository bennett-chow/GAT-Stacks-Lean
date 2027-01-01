/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CollapseFundamentalClass
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeVanishing

/-!
# Reading the degree at one point of the target

We work with integral singular homology. The proof uses the local orientation
and fundamental class theorems in DifferentialGeometry, including its
integration of Ayush Khaitan's canonical-topology library.
-/

open Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

noncomputable section

namespace RicciFlow.Poincare.LocalDegree

universe u

variable {X Z : OrientedThreeStage.{u}} [ConnectedSpace Z.Carrier]

-- BEGIN READER read_at_point
/-- A single point detects equality of top classes in the connected target. -/
theorem read_at_point (z : Z.Carrier) :
    Function.Injective (integralAbsoluteToRelative 3 ({z}ᶜ : Set Z.Carrier)) := by
  intro a b h
  obtain ⟨m, rfl⟩ := (fundamentalClass_generator Z.orientation).surjective a
  obtain ⟨n, rfl⟩ := (fundamentalClass_generator Z.orientation).surjective b
  change (absoluteToRelative Z.Carrier ({z}ᶜ) 3).hom (m • fundamentalClass Z.orientation) =
    (absoluteToRelative Z.Carrier ({z}ᶜ) 3).hom (n • fundamentalClass Z.orientation) at h
  rw [map_zsmul, map_zsmul] at h
  have hmn : m = n := (localOrientationClass_generator Z.orientation z).injective (by
    simpa only [fundamentalClass_local] using h)
  rw [hmn]
-- END READER read_at_point

-- BEGIN READER degree_from_pair
/-- If the complement of x maps off z, the local coefficient at z equals
the global degree. No differentiability is required here. -/
theorem degree_from_pair (f : C(X.Carrier, Z.Carrier)) (x : X.Carrier) (z : Z.Carrier)
    (hf : MapsTo f ({x}ᶜ) ({z}ᶜ)) (m : ℤ) :
    orientedDegree X.orientation Z.orientation f = m ↔
      integralRelativeHomologyMap 3 f hf (localOrientationClass X.orientation x) =
        m • localOrientationClass Z.orientation z := by
  rw [orientedDegree_eq_iff]
  have hinj := read_at_point (Z := Z) z
  refine (hinj.eq_iff (a := integralSingularHomologyMap 3 f (fundamentalClass X.orientation))
    (b := m • fundamentalClass Z.orientation)).symm.trans ?_
  have hnat : integralAbsoluteToRelative 3 ({z}ᶜ)
      (integralSingularHomologyMap 3 f (fundamentalClass X.orientation)) =
      integralRelativeHomologyMap 3 f hf
        (integralAbsoluteToRelative 3 ({x}ᶜ : Set X.Carrier) (fundamentalClass X.orientation)) :=
    LinearMap.congr_fun (integralAbsoluteToRelative_natural 3 f hf) (fundamentalClass X.orientation)
  have hx : integralAbsoluteToRelative 3 ({x}ᶜ) (fundamentalClass X.orientation) =
      localOrientationClass X.orientation x := fundamentalClass_local X.orientation x
  have hz : integralAbsoluteToRelative 3 ({z}ᶜ) (fundamentalClass Z.orientation) =
      localOrientationClass Z.orientation z := fundamentalClass_local Z.orientation z
  have h₁ := hnat.trans (congrArg (integralRelativeHomologyMap 3 f hf) hx)
  have h₂ : integralAbsoluteToRelative 3 ({z}ᶜ) (m • fundamentalClass Z.orientation) =
      m • localOrientationClass Z.orientation z :=
    (map_zsmul _ _ _).trans (congrArg (m • ·) hz)
  exact ⟨fun h => h₁.symm.trans (h.trans h₂), fun h => h₁.trans (h.trans h₂.symm)⟩
-- END READER degree_from_pair

-- BEGIN READER degree_one
/-- Only the unique preimage needs a smooth local inverse and positive sign. -/
theorem degree_one (f : C(X.Carrier, Z.Carrier)) (x : X.Carrier)
    (hfiber : f ⁻¹' {f x} = {x})
    (hlocal : IsLocalDiffeomorphAt ThreeModel ThreeModel ∞ f x)
    (hpos : PreservesTangentOrientationAt X.orientation Z.orientation f x
      (hlocal.mfderivToContinuousLinearEquiv (by simp)).bijective) :
    orientedDegree X.orientation Z.orientation f = 1 := by
  have hoff : MapsTo f ({x}ᶜ) ({f x}ᶜ) := by
    intro y hy h
    exact hy (show y ∈ ({x} : Set X.Carrier) from hfiber ▸
      (show y ∈ f ⁻¹' {f x} from h))
  apply (degree_from_pair (X := X) (Z := Z) f x (f x) hoff 1).mpr
  rw [one_smul]
  exact localOrientationClass_natural_of_isLocalDiffeomorphAt
    X.orientation Z.orientation (n := ∞) (by simp) f x hlocal hoff hpos
-- END READER degree_one

-- BEGIN READER missed_point
/-- If the image misses z, use the pair (X,X) on the source side. -/
theorem missed_point (f : C(X.Carrier, Z.Carrier)) (z : Z.Carrier)
    (hmiss : ∀ x, f x ≠ z) : orientedDegree X.orientation Z.orientation f = 0 := by
  have hf : MapsTo f univ ({z}ᶜ) := fun x _ => hmiss x
  have := integralRelativeHomology_univ_subsingleton (X := X.Carrier) 3
  have hzero : integralAbsoluteToRelative 3 (univ : Set X.Carrier)
      (fundamentalClass X.orientation) = 0 := Subsingleton.elim _ _
  have hnat : integralAbsoluteToRelative 3 ({z}ᶜ)
      (integralSingularHomologyMap 3 f (fundamentalClass X.orientation)) =
      integralRelativeHomologyMap 3 f hf
        (integralAbsoluteToRelative 3 (univ : Set X.Carrier) (fundamentalClass X.orientation)) :=
    LinearMap.congr_fun (integralAbsoluteToRelative_natural 3 f hf) (fundamentalClass X.orientation)
  have h₁ := hnat.trans (congrArg (integralRelativeHomologyMap 3 f hf) hzero)
  apply (orientedDegree_eq_iff X.orientation Z.orientation f 0).mpr
  rw [zero_smul]
  apply read_at_point (Z := Z) z
  exact (h₁.trans (map_zero _)).trans (map_zero _).symm
-- END READER missed_point

-- BEGIN READER retained_child
/-- At surgery the comparison support supplies the map. The geometric
lemmas supply the point, the entire fiber, the local inverse and its sign. -/
theorem retained_child {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} {G : GeometricCutoffRecord H i parameters}
    {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c) :
    let : ConnectedSpace (G.Child c).Carrier := (H.stage i.succ).component_connected c
    orientedDegree (G.Parent c).orientation (G.Child c).orientation
      K.canonicalWholeParentMap = 1 := by
  let : ConnectedSpace (G.Child c).Carrier := (H.stage i.succ).component_connected c
  obtain ⟨x, hx, hfiber⟩ := K.exists_rfs_whole_parent_map_singleton_fiber
  let p := G.transition.childCoreIntoParent c x
  have hp : K.canonicalWholeParentMap p = G.transition.childCoreInclusion c x :=
    K.rfs_whole_parent_map_childCore x
  obtain ⟨_, hpos⟩ := K.rfs_whole_parent_map_preservesTangentOrientationAt_childCore x hx
  exact degree_one (X := G.Parent c) (Z := G.Child c) K.canonicalWholeParentMap p
    (by rw [hp]; exact hfiber)
    (K.rfs_whole_parent_map_isLocalDiffeomorphAt_childCore x hx) hpos
-- END READER retained_child

end RicciFlow.Poincare.LocalDegree
