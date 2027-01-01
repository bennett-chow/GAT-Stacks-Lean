/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Topology.Homology.HurewiczTwo
import DifferentialGeometry.Topology.Homology.HurewiczThree
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! # Spherical representatives for the cycle used in finite extinction

The two geometric inverse constructions and their boundary identities are proved in
DifferentialGeometry at 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
-/

noncomputable section

namespace RicciFlow.Topology.FirstSphereClass

open DifferentialGeometry.Topology

universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X)

-- BEGIN READER triangle_boundary
theorem triangle_boundary (b : (integralSingularChains X).X 3) :
    integralSingularTriangleSpherePairing x ((integralSingularChains X).d 3 2 b) = 0 := by
  exact integralSingularTriangleSpherePairing_boundary x b
-- END READER triangle_boundary

-- BEGIN READER triangle_inverse
theorem triangle_inverse (a : HomotopyGroup (Fin 2) X x) (z : integralSingularHomology 2 X) :
    (integralSingularTriangleSphereHomologyPairing x
      (sphereHurewicz 1 x triangleSphereFundamentalClass a)).toMul = a ∧
    sphereHurewicz 1 x triangleSphereFundamentalClass
      (integralSingularTriangleSphereHomologyPairing x z).toMul = z := by
  constructor
  · exact congrArg Additive.toMul (integralSingularTriangleSphereHomologyPairing_sphereHurewicz x a)
  · exact sphereHurewicz_integralSingularTriangleSphereHomologyPairing x z
-- END READER triangle_inverse

-- BEGIN READER pi_two_vanishes
theorem pi_two_vanishes [Subsingleton (integralSingularHomology 2 X)] :
    Subsingleton (HomotopyGroup (Fin 2) X x) := by
  refine ⟨fun a b => ?_⟩
  exact (bijective_sphereHurewicz_triangleSphereFundamentalClass x).injective
    (Subsingleton.elim _ _)
-- END READER pi_two_vanishes

-- BEGIN READER tetrahedron_boundary
theorem tetrahedron_boundary [Subsingleton (HomotopyGroup (Fin 2) X x)]
    (b : (integralSingularChains X).X 4) :
    integralSingularTetrahedronSpherePairing x ((integralSingularChains X).d 4 3 b) = 0 := by
  exact integralSingularTetrahedronSpherePairing_boundary x b
-- END READER tetrahedron_boundary

-- BEGIN READER tetrahedron_inverse
theorem tetrahedron_inverse [Subsingleton (HomotopyGroup (Fin 2) X x)]
    (a : HomotopyGroup (Fin 3) X x) (z : integralSingularHomology 3 X) :
    (integralSingularTetrahedronSphereHomologyPairing x
      (sphereHurewicz 2 x tetrahedronSphereFundamentalClass a)).toMul = a ∧
    sphereHurewicz 2 x tetrahedronSphereFundamentalClass
      (integralSingularTetrahedronSphereHomologyPairing x z).toMul = z := by
  constructor
  · exact congrArg Additive.toMul
      (integralSingularTetrahedronSphereHomologyPairing_sphereHurewicz x a)
  · exact sphereHurewicz_integralSingularTetrahedronSphereHomologyPairing x z
-- END READER tetrahedron_inverse

-- BEGIN READER sphere_for_cycle
theorem sphere_for_cycle [Subsingleton (integralSingularHomology 2 X)]
    (z : integralSingularHomology 3 X) :
    ∃! a : HomotopyGroup (Fin 3) X x,
      sphereHurewicz 2 x tetrahedronSphereFundamentalClass a = z := by
  let _ := pi_two_vanishes x
  let h := bijective_sphereHurewicz_tetrahedronSphereFundamentalClass x
  obtain ⟨a, ha⟩ := h.surjective z
  exact ⟨a, ha, fun b hb => h.injective (hb.trans ha.symm)⟩
-- END READER sphere_for_cycle

-- BEGIN READER sphere_for_oriented_generator
theorem sphere_for_oriented_generator [Subsingleton (integralSingularHomology 2 X)]
    (orientation : integralSingularHomology 3 X ≃+ ℤ) :
    ∃! a : HomotopyGroup (Fin 3) X x,
      orientation (sphereHurewicz 2 x tetrahedronSphereFundamentalClass a) = 1 := by
  obtain ⟨a, ha, unique⟩ := sphere_for_cycle x (orientation.symm 1)
  refine ⟨a, (congrArg orientation ha).trans (orientation.apply_symm_apply 1), ?_⟩
  intro b hb
  apply unique
  apply orientation.injective
  simpa using hb
-- END READER sphere_for_oriented_generator

omit [SimplyConnectedSpace X] in
-- BEGIN READER carry_sphere_to_child
theorem carry_sphere_to_child {Y : Type u} [TopologicalSpace Y]
    (f : C(X, Y)) (a : HomotopyGroup (Fin 3) X x) :
    sphereHurewicz 2 (f x) tetrahedronSphereFundamentalClass
      (homotopyGroupBasedMap f x (f x) rfl a) =
        integralSingularHomologyMap 3 f
          (sphereHurewicz 2 x tetrahedronSphereFundamentalClass a) := by
  exact sphereHurewicz_natural 2 f x (f x) rfl tetrahedronSphereFundamentalClass a
-- END READER carry_sphere_to_child


open CategoryTheory SimplexCategory
open scoped Simplicial

-- BEGIN READER repeated_last_faces
theorem repeated_last_faces (n : ℕ) :
    let i := Fin.last n
    (δ i.castSucc ≫ σ i = 𝟙 ⦋n⦌) ∧ (δ i.succ ≫ σ i = 𝟙 ⦋n⦌) := by
  exact ⟨δ_comp_σ_self, δ_comp_σ_succ⟩
-- END READER repeated_last_faces

abbrev Triangle := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
abbrev Tetrahedron := Convexity.StdSimplex.coordinateSet ℝ (Fin 4)

/-- The affine fold in Figure 14.4, on the closed standard simplex. -/
def foldTetrahedron (p : Tetrahedron) : Triangle :=
  ⟨![p.1 0, p.1 1, p.1 2 + p.1 3], by
    constructor
    · intro i
      fin_cases i
      · exact p.2.1 0
      · exact p.2.1 1
      · exact add_nonneg (p.2.1 2) (p.2.1 3)
    · simpa [Fin.sum_univ_three, Fin.sum_univ_four, add_assoc] using p.2.2⟩

-- BEGIN READER fold_coordinates
theorem fold_coordinates (p : Tetrahedron) :
    (foldTetrahedron p).1 = ![p.1 0, p.1 1, p.1 2 + p.1 3] := by
  rfl
-- END READER fold_coordinates

-- BEGIN READER fold_continuous
theorem fold_continuous : Continuous foldTetrahedron := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have ev (k : Fin 4) : Continuous (fun p : Tetrahedron => p.1 k) :=
    (continuous_apply k).comp continuous_subtype_val
  fin_cases j
  · exact ev 0
  · exact ev 1
  · exact (ev 2).add (ev 3)
-- END READER fold_continuous

def liftOmitThree (u : Triangle) : Tetrahedron :=
  ⟨![u.1 0, u.1 1, u.1 2, 0], by
    constructor
    · intro i
      fin_cases i
      · exact u.2.1 0
      · exact u.2.1 1
      · exact u.2.1 2
      · exact le_rfl
    · simpa [Fin.sum_univ_three, Fin.sum_univ_four] using u.2.2⟩

def liftOmitTwo (u : Triangle) : Tetrahedron :=
  ⟨![u.1 0, u.1 1, 0, u.1 2], by
    constructor
    · intro i
      fin_cases i
      · exact u.2.1 0
      · exact u.2.1 1
      · exact le_rfl
      · exact u.2.1 2
    · simpa [Fin.sum_univ_three, Fin.sum_univ_four] using u.2.2⟩

-- BEGIN READER surviving_face_maps
theorem surviving_face_maps (u : Triangle) :
    foldTetrahedron (liftOmitTwo u) = u ∧ foldTetrahedron (liftOmitThree u) = u := by
  constructor <;> apply Subtype.ext <;> funext i <;> fin_cases i <;>
    simp [foldTetrahedron, liftOmitTwo, liftOmitThree]
-- END READER surviving_face_maps

-- BEGIN READER other_faces_land_on_rim
theorem other_faces_land_on_rim (p : Tetrahedron) (h : p.1 0 = 0 ∨ p.1 1 = 0) :
    ∃ j : Fin 3, (foldTetrahedron p).1 j = 0 := by
  rcases h with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
-- END READER other_faces_land_on_rim

-- BEGIN READER two_boundary_preimages
theorem two_boundary_preimages (u : Triangle) (hu : ∀ j, 0 < u.1 j) (p : Tetrahedron)
    (hp : ∃ i, p.1 i = 0) :
    foldTetrahedron p = u ↔ p = liftOmitTwo u ∨ p = liftOmitThree u := by
  constructor
  · intro heq
    have h0 : p.1 0 = u.1 0 := congrArg (fun q : Triangle => q.1 0) heq
    have h1 : p.1 1 = u.1 1 := congrArg (fun q : Triangle => q.1 1) heq
    have h23 : p.1 2 + p.1 3 = u.1 2 := congrArg (fun q : Triangle => q.1 2) heq
    obtain ⟨i, hi⟩ := hp
    fin_cases i
    · exact False.elim ((hu 0).ne' (h0.symm.trans hi))
    · exact False.elim ((hu 1).ne' (h1.symm.trans hi))
    · left
      change p.1 2 = 0 at hi
      have h3 : p.1 3 = u.1 2 := by simpa [hi] using h23
      apply Subtype.ext
      funext j
      fin_cases j
      · exact h0
      · exact h1
      · exact hi
      · exact h3
    · right
      change p.1 3 = 0 at hi
      have h2 : p.1 2 = u.1 2 := by simpa [hi] using h23
      apply Subtype.ext
      funext j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact hi
  · rintro (rfl | rfl)
    · exact (surviving_face_maps _).1
    · exact (surviving_face_maps _).2
-- END READER two_boundary_preimages

-- BEGIN READER distinct_boundary_preimages
theorem distinct_boundary_preimages (u : Triangle) (hu : 0 < u.1 2) :
    liftOmitTwo u ≠ liftOmitThree u := by
  intro h
  have h2 : (0 : ℝ) = u.1 2 := congrArg (fun p : Tetrahedron => p.1 2) h
  exact hu.ne h2
-- END READER distinct_boundary_preimages


end RicciFlow.Topology.FirstSphereClass
