/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoIntersection
public import Mathlib.Algebra.CharP.Two

/-! # The degree-two cohomological Wu class

On a closed simply connected four-manifold, the actual mod-two square functional has a unique
representative under the actual perfect cup pairing. This defines the cohomological degree-two
Wu class and proves its whole-lattice parity criterion. The tangent-bundle identity with
Stiefel--Whitney classes is a separate theorem, not a hypothesis or a definition here.
-/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

/-- Over the two-element field, the diagonal of a symmetric bilinear form is linear. -/
@[expose] def modTwoDiagonalFunctional {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (hB : B.IsSymm) : V →ₗ[ZMod 2] ZMod 2 where
  toFun a := B a a
  map_add' a b := by
    simp only [map_add, LinearMap.add_apply]
    rw [hB.eq b a]
    calc
      (B a a + B a b) + (B a b + B b b) =
          B a a + (B a b + B a b) + B b b := by ring
      _ = B a a + B b b := by rw [CharTwo.add_self_eq_zero, add_zero]
  map_smul' c a := by
    change B (c • a) (c • a) = c * B a a
    rw [B.map_smul, LinearMap.smul_apply, (B a).map_smul]
    change c * (c * B a a) = c * B a a
    have hc : ∀ t : ZMod 2, t * t = t := by decide
    rw [← mul_assoc, hc c]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
variable (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)

/-- The unique actual mod-two degree-two class representing evaluation of cup squares. -/
@[expose] def cohomologicalWuTwo : singularModuleCohomology (ZMod 2) 2 X := by
  let := modTwoIntersection_isPerfPair u hu
  exact (modTwoIntersection u).toPerfPair.symm
    (modTwoDiagonalFunctional (modTwoIntersection u) (modTwoIntersection_isSymm u hu))

/-- The defining Wu pairing identity holds for every actual mod-two degree-two class. -/
theorem cohomologicalWuTwo_pairing (a : singularModuleCohomology (ZMod 2) 2 X) :
    modTwoIntersection u (cohomologicalWuTwo u hu) a = modTwoIntersection u a a := by
  let := modTwoIntersection_isPerfPair u hu
  exact LinearMap.congr_fun (LinearMap.apply_symm_toPerfPair_self (modTwoIntersection u)
    (modTwoDiagonalFunctional (modTwoIntersection u) (modTwoIntersection_isSymm u hu))) a

/-- The cup-square identity characterizes the actual cohomological Wu class uniquely. -/
theorem cohomologicalWuTwo_eq_iff (w : singularModuleCohomology (ZMod 2) 2 X) :
    w = cohomologicalWuTwo u hu ↔
      ∀ a : singularModuleCohomology (ZMod 2) 2 X,
        modTwoIntersection u w a = modTwoIntersection u a a := by
  constructor
  · rintro rfl
    exact cohomologicalWuTwo_pairing u hu
  · intro hw
    apply sub_eq_zero.mp
    apply modTwoIntersection_separatingLeft u hu
    intro a
    rw [map_sub, LinearMap.sub_apply, hw, cohomologicalWuTwo_pairing, sub_self]

/-- Vanishing of the cohomological Wu class is exactly alternation of the entire mod-two form. -/
theorem cohomologicalWuTwo_eq_zero_iff :
    cohomologicalWuTwo u hu = 0 ↔
      ∀ a : singularModuleCohomology (ZMod 2) 2 X, modTwoIntersection u a a = 0 := by
  constructor
  · intro h a
    have hp := cohomologicalWuTwo_pairing u hu a
    rw [h, map_zero, LinearMap.zero_apply] at hp
    exact hp.symm
  · intro h
    exact ((cohomologicalWuTwo_eq_iff u hu 0).mpr (by
      intro a
      rw [map_zero, LinearMap.zero_apply, h a])).symm

/-- Whole-lattice evenness is equivalent to the vanishing of the actual degree-two Wu class. -/
theorem integralIntersection_even_iff_cohomologicalWuTwo_zero :
    (∀ a : IntegralH2 X, Even (intersectionForm u a a)) ↔ cohomologicalWuTwo u hu = 0 := by
  rw [cohomologicalWuTwo_eq_zero_iff, integralIntersection_even_iff_modTwo_diagonal_zero u hu]

/-- The canonical integral intersection lattice has the same whole-lattice Wu criterion. -/
theorem intersectionLattice_isEven_iff_cohomologicalWuTwo_zero :
    (intersectionLattice u hu).IsEven ↔ cohomologicalWuTwo u hu = 0 := by
  rw [intersectionLattice_isEven_iff, integralIntersection_even_iff_cohomologicalWuTwo_zero]

end Smoothability
