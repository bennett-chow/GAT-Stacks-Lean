/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenGluingRelative
public import Smoothability.Topology.OpenGluingHomology
public import Smoothability.Topology.ModuleCohomologyGluing
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-! # The actual relative intersection isometry for an open gluing -/

public section
noncomputable section

open TopologicalSpace

namespace Smoothability.OpenGluing

variable (k : Type) [Field k]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {U : Opens X} {V : Opens Y} (e : U ≃ₜ V)
variable [Subsingleton (singularModuleHomology k 1 U)]
  [Subsingleton (singularModuleHomology k 2 U)]

local instance overlapCohomologyOne : Subsingleton (singularModuleCohomology k 1 U) :=
  (singularModuleEvaluationEquiv 1 k).injective.subsingleton

local instance overlapCohomologyTwo : Subsingleton (singularModuleCohomology k 2 U) :=
  (singularModuleEvaluationEquiv 2 k).injective.subsingleton

omit [Subsingleton (singularModuleHomology k 2 U)] in
include e in
theorem rightOverlapCohomologyOne : Subsingleton (singularModuleCohomology k 1 V) :=
  (singularModuleCohomologyMap_homeomorph_injective k 1 e).subsingleton

omit [Subsingleton (singularModuleHomology k 1 U)] in
include e in
theorem rightOverlapCohomologyTwo : Subsingleton (singularModuleCohomology k 2 V) :=
  (singularModuleCohomologyMap_homeomorph_injective k 2 e).subsingleton

/-- Right relative evaluation, with overlap vanishing transported by the actual gluing map. -/
@[expose] def rightRelativeFormFromLeft (u : singularModuleHomology k 4 (OpenGluing e)) :
    LinearMap.BilinForm k (singularModuleCohomology k 2 Y) := by
  let := rightOverlapCohomologyOne k e
  let := rightOverlapCohomologyTwo k e
  exact rightRelativeForm e k u

/-- The actual sum of the two homology inclusion maps is bijective. -/
theorem moduleHomologyTwoInclusion_bijective : Function.Bijective
    ((singularModuleHomologyMap k 2 (left e)).coprod
      (singularModuleHomologyMap k 2 (right e))) := by
  have he : (moduleHomologyEquiv k e 1).toLinearMap =
      (singularModuleHomologyMap k 2 (left e)).coprod
        (singularModuleHomologyMap k 2 (right e)) := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    exact moduleHomologyEquiv_apply k e 1 a b
  rw [← he]
  exact (moduleHomologyEquiv k e 1).bijective

/-- The original degree-two cohomology restriction maps form an equivalence. -/
@[expose] def moduleCohomologyTwoEquiv :
    singularModuleCohomology k 2 (OpenGluing e) ≃ₗ[k]
      (singularModuleCohomology k 2 X × singularModuleCohomology k 2 Y) :=
  singularModuleCohomologyGluingEquiv 2 k (left e) (right e)
    (moduleHomologyTwoInclusion_bijective k e)

theorem moduleCohomologyTwoEquiv_symm_left
    (a : singularModuleCohomology k 2 X) (b : singularModuleCohomology k 2 Y) :
    singularModuleCohomologyMap k 2 (left e) ((moduleCohomologyTwoEquiv k e).symm (a, b)) = a :=
  congrArg Prod.fst ((moduleCohomologyTwoEquiv k e).apply_symm_apply (a, b))

theorem moduleCohomologyTwoEquiv_symm_right
    (a : singularModuleCohomology k 2 X) (b : singularModuleCohomology k 2 Y) :
    singularModuleCohomologyMap k 2 (right e)
      ((moduleCohomologyTwoEquiv k e).symm (a, b)) = b :=
  congrArg Prod.snd ((moduleCohomologyTwoEquiv k e).apply_symm_apply (a, b))

/-- The reconstructed class is the sum of its two extensions by zero on the other piece. -/
theorem moduleCohomologyTwoEquiv_symm_add
    (a : singularModuleCohomology k 2 X) (b : singularModuleCohomology k 2 Y) :
    (moduleCohomologyTwoEquiv k e).symm (a, 0) +
      (moduleCohomologyTwoEquiv k e).symm (0, b) =
      (moduleCohomologyTwoEquiv k e).symm (a, b) := by
  rw [← map_add]
  congr 1
  simp

/-- The actual global cup pairing is the sum of relative evaluations on the original pieces. -/
theorem intersection_relative_split (u : singularModuleHomology k 4 (OpenGluing e))
    (a c : singularModuleCohomology k 2 X) (b d : singularModuleCohomology k 2 Y) :
    singularModuleIntersection k u ((moduleCohomologyTwoEquiv k e).symm (a, b))
      ((moduleCohomologyTwoEquiv k e).symm (c, d)) =
      leftRelativeForm e k u a c + rightRelativeFormFromLeft k e u b d := by
  let := rightOverlapCohomologyOne k e
  let := rightOverlapCohomologyTwo k e
  have hL := leftRelativeForm_localization e k u
    ((moduleCohomologyTwoEquiv k e).symm (a, 0))
    ((moduleCohomologyTwoEquiv k e).symm (c, 0))
    (moduleCohomologyTwoEquiv_symm_right k e a 0)
  rw [moduleCohomologyTwoEquiv_symm_left, moduleCohomologyTwoEquiv_symm_left] at hL
  have hR := rightRelativeForm_localization e k u
    ((moduleCohomologyTwoEquiv k e).symm (0, b))
    ((moduleCohomologyTwoEquiv k e).symm (0, d))
    (moduleCohomologyTwoEquiv_symm_left k e 0 b)
  rw [moduleCohomologyTwoEquiv_symm_right, moduleCohomologyTwoEquiv_symm_right] at hR
  have hLR := singularModuleIntersection_eq_zero_of_embedding_cover k
    (left e) (isOpenEmbedding_left e) (right e) (isOpenEmbedding_right e)
    (range_left_union_range_right e)
    ((moduleCohomologyTwoEquiv k e).symm (a, 0))
    ((moduleCohomologyTwoEquiv k e).symm (0, d))
    (moduleCohomologyTwoEquiv_symm_right k e a 0)
    (moduleCohomologyTwoEquiv_symm_left k e 0 d) u
  have hRL := singularModuleIntersection_eq_zero_of_embedding_cover k
    (right e) (isOpenEmbedding_right e) (left e) (isOpenEmbedding_left e)
    (by rw [Set.union_comm]; exact range_left_union_range_right e)
    ((moduleCohomologyTwoEquiv k e).symm (0, b))
    ((moduleCohomologyTwoEquiv k e).symm (c, 0))
    (moduleCohomologyTwoEquiv_symm_left k e 0 b)
    (moduleCohomologyTwoEquiv_symm_right k e c 0) u
  change _ = leftRelativeForm e k u a c + rightRelativeForm e k u b d
  rw [← moduleCohomologyTwoEquiv_symm_add k e a b,
    ← moduleCohomologyTwoEquiv_symm_add k e c d]
  simp only [map_add, LinearMap.add_apply, hLR, hRL, add_zero, zero_add, ← hL, ← hR]

/-- An actual relative intersection isometry for every open gluing with vanishing overlap
homology in degrees one and two. No manifold, dimension or orientation data is assigned. -/
@[expose] def intersectionRelativeIsometry
    (u : singularModuleHomology k 4 (OpenGluing e)) :
    (singularModuleIntersection k u).IsometryEquiv
      ((leftRelativeForm e k u).prod (rightRelativeFormFromLeft k e u)) where
  toLinearEquiv := moduleCohomologyTwoEquiv k e
  map_app' a b := by
    have h := intersection_relative_split k e u
      ((moduleCohomologyTwoEquiv k e) a).1 ((moduleCohomologyTwoEquiv k e) b).1
      ((moduleCohomologyTwoEquiv k e) a).2 ((moduleCohomologyTwoEquiv k e) b).2
    simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply] at h
    rw [LinearMap.BilinForm.prod_apply]
    exact h.symm

end Smoothability.OpenGluing
