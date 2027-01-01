/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.Sphere.Round.GreatCircle
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import DifferentialGeometry.Topology.ProjectiveSpace.Real
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The projective semicircle and the fundamental group of real projective three-space

Lift a loop based at the line through z, starting the lift at z. Its endpoint is
z or its antipode. The projected great semicircle represents the nonzero class in
ℤ/2, and traversing it twice gives a loop homotopic to the constant loop with
the basepoint fixed.

With Lean 4.35.0-rc3 and the public DifferentialGeometry library at commit
`10ddf1ae376ca4679fbeca5631e37de9f1a32342`, build the imports and run
`lake env lean -DwarningAsError=true ProjectiveSemicircle.lean`.
-/

/-! # The projected great semicircle in round real projective three-space -/

namespace DifferentialGeometry.Geometry

open scoped _root_.Manifold ContDiff RealInnerProductSpace unitInterval

private instance semicircleFinrank :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- Trace the great circle from z to its antipode through the unit direction u. -/
noncomputable def greatSemicircleToAntipode (z : Topology.SphereThree)
    (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (hzu : ⟪(z : EuclideanSpace ℝ (Fin 4)), u⟫ = 0) :
    Path z (-z) where
  toFun t := greatCircle z u hu hzu (Real.pi * (t : ℝ))
  continuous_toFun := (greatCircle_smooth (n := 3) z u hu hzu).continuous.comp
    (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by
    apply Subtype.ext
    simp [greatCircle_val]
-- End of greatSemicircleToAntipode

/-- A path with antipodal endpoints projects to a loop at their common line. -/
noncomputable def projectiveThreeLoop {z : Topology.SphereThree} (c : Path z (-z)) :
    Path (realProjectiveSpaceQuotientMap z) (realProjectiveSpaceQuotientMap z) :=
  (c.map realProjectiveSpaceQuotientMap_isCoveringMap.continuous).cast rfl
    (realProjectiveSpaceQuotientMap_eq_iff.mpr (Or.inr (by simp)))
-- End of projectiveThreeLoop

/-- An endpoint-preserving contraction would identify the lift ending at -z with
the constant lift ending at z. -/
theorem projectiveThreeLoop_not_nullhomotopic {z : Topology.SphereThree} (c : Path z (-z)) :
    ¬ (projectiveThreeLoop c).Homotopic (Path.refl (realProjectiveSpaceQuotientMap z)) := by
  intro h
  let hp := realProjectiveSpaceQuotientMap_isCoveringMap (E := EuclideanSpace ℝ (Fin 4))
  let b := projectiveThreeLoop c
  have hc : c.toContinuousMap = hp.liftPath b.toContinuousMap z b.source :=
    (hp.eq_liftPath_iff' b.source).mpr ⟨rfl, c.source⟩
  have he := hp.liftPath_apply_one_eq_of_homotopicRel
    (γ₀ := b.toContinuousMap) (γ₁ := .const _ (realProjectiveSpaceQuotientMap z)) h z b.source rfl
  rw [← hc, hp.liftPath_const (e := z) (x := realProjectiveSpaceQuotientMap z) rfl] at he
  have hend : -z = z := c.target.symm.trans he
  exact (ne_neg_of_mem_unit_sphere ℝ z) hend.symm
-- End of projectiveThreeLoop_not_nullhomotopic

/-- The great semicircle in the illustration projects to a noncontractible based loop. -/
theorem projectiveThree_semicircle_not_nullhomotopic (z : Topology.SphereThree)
    (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (hzu : ⟪(z : EuclideanSpace ℝ (Fin 4)), u⟫ = 0) :
    ¬ (projectiveThreeLoop (greatSemicircleToAntipode z u hu hzu)).Homotopic
      (Path.refl (realProjectiveSpaceQuotientMap z)) := by
  exact projectiveThreeLoop_not_nullhomotopic _
-- End of projectiveThree_semicircle_not_nullhomotopic

end DifferentialGeometry.Geometry

/-! # Two traversals of a projective loop lifted to the sphere -/

namespace DifferentialGeometry.Geometry

/-- After a path reaches the antipode, its antipodal translate continues it back to its start. -/
noncomputable def antipodalDoubleLift {z : Topology.SphereThree} (c : Path z (-z)) : Path z z :=
  c.trans ((c.map (realProjectiveSpaceAntipodalHomeomorph _).continuous).cast rfl
    (Subtype.ext (by simp [realProjectiveSpaceAntipodalHomeomorph_coe])))
-- End of antipodalDoubleLift

/-- The second half of this closed lift projects to the same parametrized path as the first. -/
theorem antipodalDoubleLift_projection {z : Topology.SphereThree} (c : Path z (-z)) :
    (antipodalDoubleLift c).map realProjectiveSpaceQuotientMap_isCoveringMap.continuous =
      (projectiveThreeLoop c).trans (projectiveThreeLoop c) := by
  rw [antipodalDoubleLift, Path.map_trans]
  ext t
  rw [Path.trans_apply, Path.trans_apply]
  split
  · rfl
  · exact realProjectiveSpaceQuotientMap_eq_iff.mpr (Or.inr rfl)
-- End of antipodalDoubleLift_projection

/-- The twice-traversed loop contracts by projecting a based contraction of its closed lift. -/
theorem projectiveThreeLoop_twice_nullhomotopic {z : Topology.SphereThree} (c : Path z (-z)) :
    ((projectiveThreeLoop c).trans (projectiveThreeLoop c)).Homotopic
      (Path.refl (realProjectiveSpaceQuotientMap z)) := by
  rw [← antipodalDoubleLift_projection]
  have h := SimplyConnectedSpace.paths_homotopic (antipodalDoubleLift c) (Path.refl z)
  exact h.map ⟨realProjectiveSpaceQuotientMap,
    realProjectiveSpaceQuotientMap_isCoveringMap.continuous⟩
-- End of projectiveThreeLoop_twice_nullhomotopic

end DifferentialGeometry.Geometry

/-! # The semicircle as generator of the fundamental group of real projective three-space -/

namespace DifferentialGeometry.Geometry

/-- Monodromy on the two-point fiber identifies the based fundamental group with ℤ/2.
The chosen lift is the starting point of the semicircle. -/
noncomputable def projectiveThreeFundamentalGroupEquiv (z : Topology.SphereThree) :
    FundamentalGroup RealProjectiveThreeSpace (realProjectiveSpaceQuotientMap z) ≃*
      Multiplicative (ZMod 2) := by
  let G := realProjectiveSpaceAntipodalGroup (EuclideanSpace ℝ (Fin 4))
  let hp := realProjectiveSpaceQuotientMap_isQuotientCoveringMap (E := EuclideanSpace ℝ (Fin 4))
  let e := hp.fundamentalGroupEquiv ⟨z, rfl⟩
  have hG : Nat.card G = 2 := by
    dsimp only [G]
    rw [realProjectiveSpaceAntipodalGroup, Nat.card_zpowers,
      realProjectiveSpaceAntipodalHomeomorph_orderOf]
  let antipode : G := ⟨_, Subgroup.mem_zpowers _⟩
  have generates (g : G) : g ∈ Subgroup.zpowers antipode := by
    obtain ⟨k, hk⟩ := g.property
    exact ⟨k, Subtype.ext hk⟩
  exact (e.trans (MulEquiv.inv' G).symm).trans (zmodMulEquivOfGenerator generates hG).symm
-- End of projectiveThreeFundamentalGroupEquiv

/-- The class of any projected path from a lift to its antipode is 1 mod 2. -/
theorem projectiveThreeLoop_generator {z : Topology.SphereThree} (c : Path z (-z)) :
    projectiveThreeFundamentalGroupEquiv z (.fromPath ⟦projectiveThreeLoop c⟧) =
      Multiplicative.ofAdd (1 : ZMod 2) := by
  let e := projectiveThreeFundamentalGroupEquiv z
  let g := FundamentalGroup.fromPath ⟦projectiveThreeLoop c⟧
  have hg : g ≠ 1 := fun h => projectiveThreeLoop_not_nullhomotopic c
    (Path.Homotopic.Quotient.exact h)
  have hne : e g ≠ 1 := fun h => hg (e.injective (h.trans e.map_one.symm))
  have htwo : ∀ a : Multiplicative (ZMod 2), a ≠ 1 → a = Multiplicative.ofAdd 1 := by decide
  exact htwo (e g) hne
-- End of projectiveThreeLoop_generator

/-- Every based loop represents the identity or this same projected antipodal path. -/
theorem projectiveThreeLoop_classes {z : Topology.SphereThree} (c : Path z (-z))
    (g : FundamentalGroup RealProjectiveThreeSpace (realProjectiveSpaceQuotientMap z)) :
    g = 1 ∨ g = .fromPath ⟦projectiveThreeLoop c⟧ := by
  let e := projectiveThreeFundamentalGroupEquiv z
  have htwo : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  rcases htwo (e g) with h | h
  · exact Or.inl (e.injective (h.trans e.map_one.symm))
  · exact Or.inr (e.injective (h.trans (projectiveThreeLoop_generator c).symm))
-- End of projectiveThreeLoop_classes

/-- The cyclic subgroup generated by one traversal is the entire based fundamental group. -/
theorem projectiveThreeLoop_zpowers_eq_top {z : Topology.SphereThree} (c : Path z (-z)) :
    Subgroup.zpowers (FundamentalGroup.fromPath ⟦projectiveThreeLoop c⟧) = ⊤ := by
  apply top_unique
  intro g _
  rcases projectiveThreeLoop_classes c g with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _
-- End of projectiveThreeLoop_zpowers_eq_top

end DifferentialGeometry.Geometry

/-! # Classifying based projective loops by their lifted endpoints -/

namespace DifferentialGeometry.Geometry

/-- The endpoint of the lift of a projective loop beginning at the chosen unit vector. -/
noncomputable def projectiveThreeLiftEndpoint (z : Topology.SphereThree)
    (b : Path (realProjectiveSpaceQuotientMap z) (realProjectiveSpaceQuotientMap z)) :
    Topology.SphereThree :=
  realProjectiveSpaceQuotientMap_isCoveringMap.liftPath b.toContinuousMap z b.source 1
-- End of projectiveThreeLiftEndpoint

/-- Two loops based at the same projective line are homotopic fixing the basepoint
exactly when their lifts beginning at the same unit vector have the same endpoint. -/
theorem projectiveThree_homotopic_iff_liftEndpoint (z : Topology.SphereThree)
    (a b : Path (realProjectiveSpaceQuotientMap z) (realProjectiveSpaceQuotientMap z)) :
    a.Homotopic b ↔ projectiveThreeLiftEndpoint z a = projectiveThreeLiftEndpoint z b := by
  let hp := realProjectiveSpaceQuotientMap_isCoveringMap (E := EuclideanSpace ℝ (Fin 4))
  constructor
  · intro H
    exact hp.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := a.toContinuousMap) (γ₁ := b.toContinuousMap) H z a.source b.source
  · intro h
    let A : Path z (projectiveThreeLiftEndpoint z a) :=
      ⟨hp.liftPath a.toContinuousMap z a.source, hp.liftPath_zero .., rfl⟩
    let B : Path z (projectiveThreeLiftEndpoint z a) :=
      ⟨hp.liftPath b.toContinuousMap z b.source, hp.liftPath_zero .., h.symm⟩
    let π : C(Topology.SphereThree, RealProjectiveThreeSpace) :=
      ⟨realProjectiveSpaceQuotientMap, hp.continuous⟩
    have hA : π.comp A.toContinuousMap = a.toContinuousMap :=
      ContinuousMap.ext (congrFun (hp.liftPath_lifts a.toContinuousMap z a.source))
    have hB : π.comp B.toContinuousMap = b.toContinuousMap :=
      ContinuousMap.ext (congrFun (hp.liftPath_lifts b.toContinuousMap z b.source))
    have H := ContinuousMap.HomotopicRel.comp_continuousMap
      (SimplyConnectedSpace.paths_homotopic A B) π
    rwa [hA, hB] at H
-- End of projectiveThree_homotopic_iff_liftEndpoint

/-- The lift of every based loop ends at the original lift or its antipode.
The first endpoint characterizes constant loops up to based homotopy, and
the second characterizes the projection of any path to the antipode. -/
theorem projectiveThree_loop_classification (z : Topology.SphereThree) (c : Path z (-z))
    (b : Path (realProjectiveSpaceQuotientMap z) (realProjectiveSpaceQuotientMap z)) :
    (projectiveThreeLiftEndpoint z b = z ∨ projectiveThreeLiftEndpoint z b = -z) ∧
      (b.Homotopic (Path.refl _) ↔ projectiveThreeLiftEndpoint z b = z) ∧
      (b.Homotopic (projectiveThreeLoop c) ↔ projectiveThreeLiftEndpoint z b = -z) := by
  let hp := realProjectiveSpaceQuotientMap_isCoveringMap (E := EuclideanSpace ℝ (Fin 4))
  have hproj : realProjectiveSpaceQuotientMap (projectiveThreeLiftEndpoint z b) =
      realProjectiveSpaceQuotientMap z :=
    (congrFun (hp.liftPath_lifts b.toContinuousMap z b.source) 1).trans b.target
  have hid : projectiveThreeLiftEndpoint z (Path.refl _) = z :=
    congrArg (fun f => ContinuousMap.toFun f 1) (hp.liftPath_const (e := z) rfl)
  have hc : c.toContinuousMap =
      hp.liftPath (projectiveThreeLoop c).toContinuousMap z (projectiveThreeLoop c).source :=
    (hp.eq_liftPath_iff' _).mpr ⟨rfl, c.source⟩
  have hanti : projectiveThreeLiftEndpoint z (projectiveThreeLoop c) = -z :=
    (congrArg (fun f => ContinuousMap.toFun f 1) hc).symm.trans c.target
  refine ⟨(realProjectiveSpaceQuotientMap_eq_iff.mp hproj).imp_right Subtype.ext, ?_, ?_⟩
  · rw [projectiveThree_homotopic_iff_liftEndpoint, hid]
  · rw [projectiveThree_homotopic_iff_liftEndpoint, hanti]
-- End of projectiveThree_loop_classification

end DifferentialGeometry.Geometry

/-! # Reading the fundamental group of real projective three-space from the semicircle -/

namespace DifferentialGeometry.Geometry

open scoped RealInnerProductSpace

/-- Under the group isomorphism, the residue of a based loop records its lifted endpoint. -/
theorem projectiveThree_residue_iff_endpoint (z : Topology.SphereThree)
    (b : Path (realProjectiveSpaceQuotientMap z) (realProjectiveSpaceQuotientMap z)) :
    let residue := (projectiveThreeFundamentalGroupEquiv z (.fromPath ⟦b⟧)).toAdd
    (residue = 0 ↔ projectiveThreeLiftEndpoint z b = z) ∧
      (residue = 1 ↔ projectiveThreeLiftEndpoint z b = -z) := by
  let c := PathConnectedSpace.somePath z (-z)
  obtain ⟨_, hzero, hone⟩ := projectiveThree_loop_classification z c b
  let e := projectiveThreeFundamentalGroupEquiv z
  let g := FundamentalGroup.fromPath ⟦b⟧
  change (e g = 1 ↔ _) ∧ (e g = Multiplicative.ofAdd (1 : ZMod 2) ↔ _)
  constructor
  · rw [← e.map_one, e.injective.eq_iff]
    exact Path.Homotopic.Quotient.eq.trans hzero
  · rw [← projectiveThreeLoop_generator c, e.injective.eq_iff]
    exact Path.Homotopic.Quotient.eq.trans hone
-- End of projectiveThree_residue_iff_endpoint

/-- One traversal of the displayed semicircle represents 1 modulo 2 and generates
the entire based fundamental group. Traversing it twice contracts fixing the basepoint. -/
theorem projectiveThree_semicircle_generator (z : Topology.SphereThree)
    (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (hzu : ⟪(z : EuclideanSpace ℝ (Fin 4)), u⟫ = 0) :
    let b := projectiveThreeLoop (greatSemicircleToAntipode z u hu hzu)
    let g := FundamentalGroup.fromPath ⟦b⟧
    (b.trans b).Homotopic (Path.refl _) ∧
      (projectiveThreeFundamentalGroupEquiv z g).toAdd = (1 : ZMod 2) ∧
      Subgroup.zpowers g = ⊤ := by
  let c := greatSemicircleToAntipode z u hu hzu
  exact ⟨projectiveThreeLoop_twice_nullhomotopic c,
    projectiveThreeLoop_generator c, projectiveThreeLoop_zpowers_eq_top c⟩
-- End of projectiveThree_semicircle_generator

end DifferentialGeometry.Geometry
