/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Defs

/-! # Original homeomorphism families preserving a base and its zero section

A family is an actual homeomorphism of the original product `P × F`, over `P`,
preserving `(p, 0)`. Both joint continuity statements are part of this actual
homeomorphism. The inverse base and section laws are derived from the forward
laws. Parameter pullback uses the same original fibre coordinates.

Composition gives a group, with `(e * d)(z) = e(d(z))`. No topology on the
group of families, classifying space, PL structure, or characteristic class
is asserted here. In particular, the construction does not replace joint
continuity by continuity of the individual fibre maps.
-/

public section

namespace Smoothability

variable (P F : Type*) [TopologicalSpace P] [TopologicalSpace F] [Zero F]

/-- The subgroup of actual product homeomorphisms preserving the projection
and the zero section. Inverse compatibility follows from the forward laws. -/
@[expose] def topologicalHomeomorphismFamilySubgroup :
    Subgroup ((P × F) ≃ₜ (P × F)) where
  carrier := {e | (∀ z, (e z).1 = z.1) ∧ ∀ p, e (p, 0) = (p, 0)}
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    intro e d he hd
    constructor
    · intro z
      change (e (d z)).1 = z.1
      exact (he.1 (d z)).trans (hd.1 z)
    · intro p
      change e (d (p, 0)) = (p, 0)
      rw [hd.2 p, he.2 p]
  inv_mem' := by
    intro e he
    constructor
    · intro z
      change (e.symm z).1 = z.1
      have h := he.1 (e.symm z)
      rw [e.apply_symm_apply] at h
      exact h.symm
    · intro p
      change e.symm (p, 0) = (p, 0)
      have h := congrArg e.symm (he.2 p)
      rw [e.symm_apply_apply] at h
      exact h.symm

/-- A jointly continuous, jointly invertible original family fixing zero. -/
abbrev TopologicalHomeomorphismFamily : Type _ :=
  ↥(topologicalHomeomorphismFamilySubgroup P F)

namespace TopologicalHomeomorphismFamily

variable {P F} {Q R : Type*} [TopologicalSpace Q] [TopologicalSpace R]

/-- The actual homeomorphism on the original product. -/
@[expose] def homeomorph (e : TopologicalHomeomorphismFamily P F) :
    (P × F) ≃ₜ (P × F) := e.val

/-- Families are determined by their actual total maps. -/
@[ext] theorem ext {e d : TopologicalHomeomorphismFamily P F}
    (h : ∀ z, e.homeomorph z = d.homeomorph z) : e = d :=
  Subtype.ext (Homeomorph.ext h)

/-- The forward map preserves the original parameter. -/
theorem projection (e : TopologicalHomeomorphismFamily P F) (z : P × F) :
    (e.homeomorph z).1 = z.1 := e.property.1 z

/-- The forward map fixes the original zero section. -/
theorem zeroSection (e : TopologicalHomeomorphismFamily P F) (p : P) :
    e.homeomorph (p, 0) = (p, 0) := e.property.2 p

/-- The inverse base law is a consequence of forward base preservation. -/
theorem inverse_projection (e : TopologicalHomeomorphismFamily P F) (z : P × F) :
    (e.homeomorph.symm z).1 = z.1 := (e⁻¹).property.1 z

/-- The inverse fixes the original zero section without an extra hypothesis. -/
theorem inverse_zeroSection (e : TopologicalHomeomorphismFamily P F) (p : P) :
    e.homeomorph.symm (p, 0) = (p, 0) := (e⁻¹).property.2 p

/-- Forward evaluation is jointly continuous in parameter and fibre. -/
theorem continuous_evaluation (e : TopologicalHomeomorphismFamily P F) :
    Continuous fun z : P × F => (e.homeomorph z).2 :=
  continuous_snd.comp e.homeomorph.continuous

/-- Inverse evaluation is jointly continuous in parameter and fibre. -/
theorem continuous_inverse_evaluation (e : TopologicalHomeomorphismFamily P F) :
    Continuous fun z : P × F => (e.homeomorph.symm z).2 :=
  continuous_snd.comp e.homeomorph.symm.continuous

/-- The identity family is the identity on the original total space. -/
theorem one_homeomorph_apply (z : P × F) :
    (1 : TopologicalHomeomorphismFamily P F).homeomorph z = z := rfl

/-- Multiplication has the usual composition order on actual total maps. -/
theorem mul_homeomorph_apply (e d : TopologicalHomeomorphismFamily P F) (z : P × F) :
    (e * d).homeomorph z = e.homeomorph (d.homeomorph z) := rfl

/-- Group inversion uses the actual inverse homeomorphism. -/
theorem inv_homeomorph_apply (e : TopologicalHomeomorphismFamily P F) (z : P × F) :
    (e⁻¹).homeomorph z = e.homeomorph.symm z := rfl

/-- Pull an actual product homeomorphism back along a continuous parameter map.
The inverse is constructed from the original inverse, with the same parameter. -/
@[expose] def pullbackHomeomorph (f : C(Q, P))
    (e : TopologicalHomeomorphismFamily P F) : (Q × F) ≃ₜ (Q × F) where
  toFun z := (z.1, (e.homeomorph (f z.1, z.2)).2)
  invFun z := (z.1, (e.homeomorph.symm (f z.1, z.2)).2)
  left_inv z := by
    refine Prod.ext (by rfl) ?_
    change (e.homeomorph.symm (f z.1, (e.homeomorph (f z.1, z.2)).2)).2 = z.2
    have h : (f z.1, (e.homeomorph (f z.1, z.2)).2) =
        e.homeomorph (f z.1, z.2) :=
      Prod.ext (e.projection (f z.1, z.2)).symm rfl
    rw [h, e.homeomorph.symm_apply_apply]
  right_inv z := by
    refine Prod.ext (by rfl) ?_
    change (e.homeomorph (f z.1, (e.homeomorph.symm (f z.1, z.2)).2)).2 = z.2
    have h : (f z.1, (e.homeomorph.symm (f z.1, z.2)).2) =
        e.homeomorph.symm (f z.1, z.2) :=
      Prod.ext (e.inverse_projection (f z.1, z.2)).symm rfl
    rw [h, e.homeomorph.apply_symm_apply]
  continuous_toFun := continuous_fst.prodMk
    (e.continuous_evaluation.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (e.continuous_inverse_evaluation.comp
      ((f.continuous.comp continuous_fst).prodMk continuous_snd))

/-- Parameter pullback is a group homomorphism on genuine original families. -/
@[expose] def pullback (f : C(Q, P)) :
    TopologicalHomeomorphismFamily P F →* TopologicalHomeomorphismFamily Q F where
  toFun e := ⟨pullbackHomeomorph f e, ⟨fun _ => rfl, fun q => by
    change (q, (e.homeomorph (f q, 0)).2) = (q, 0)
    rw [e.zeroSection (f q)]⟩⟩
  map_one' := by
    apply ext
    intro z
    rfl
  map_mul' e d := by
    apply ext
    intro z
    change (z.1, (e.homeomorph (d.homeomorph (f z.1, z.2))).2) =
      (z.1, (e.homeomorph (f z.1, (d.homeomorph (f z.1, z.2)).2)).2)
    have h : (f z.1, (d.homeomorph (f z.1, z.2)).2) =
        d.homeomorph (f z.1, z.2) :=
      Prod.ext (d.projection (f z.1, z.2)).symm rfl
    rw [h]

/-- Forward pullback evaluation retains the original homeomorphism and fibre. -/
theorem pullback_apply (f : C(Q, P)) (e : TopologicalHomeomorphismFamily P F)
    (z : Q × F) :
    (pullback f e).homeomorph z = (z.1, (e.homeomorph (f z.1, z.2)).2) := rfl

/-- Inverse pullback evaluation retains the original inverse and fibre. -/
theorem pullback_inverse_apply (f : C(Q, P)) (e : TopologicalHomeomorphismFamily P F)
    (z : Q × F) :
    (pullback f e).homeomorph.symm z =
      (z.1, (e.homeomorph.symm (f z.1, z.2)).2) := rfl

/-- Pullback along the identity leaves the actual family unchanged. -/
theorem pullback_id (e : TopologicalHomeomorphismFamily P F) :
    pullback (ContinuousMap.id P) e = e := by
  apply ext
  intro z
  change (z.1, (e.homeomorph z).2) = e.homeomorph z
  exact Prod.ext (e.projection z).symm rfl

/-- Two parameter pullbacks agree exactly with pullback along their composite. -/
theorem pullback_comp (f : C(Q, P)) (g : C(R, Q))
    (e : TopologicalHomeomorphismFamily P F) :
    pullback (f.comp g) e = pullback g (pullback f e) := by
  apply ext
  intro z
  rfl

/-- Identity parameter pullback is the identity group homomorphism. -/
theorem pullback_id_hom :
    pullback (F := F) (ContinuousMap.id P) =
      MonoidHom.id (TopologicalHomeomorphismFamily P F) :=
  MonoidHom.ext pullback_id

/-- Parameter pullback is contravariantly functorial as a group homomorphism. -/
theorem pullback_comp_hom (f : C(Q, P)) (g : C(R, Q)) :
    pullback (F := F) (f.comp g) = (pullback g).comp (pullback f) :=
  MonoidHom.ext (pullback_comp f g)

/-- Parameter pullback commutes with actual group inversion. -/
theorem pullback_inv (f : C(Q, P)) (e : TopologicalHomeomorphismFamily P F) :
    pullback f e⁻¹ = (pullback f e)⁻¹ :=
  map_inv (pullback f) e

/-- Any fixed original homeomorphism fixing zero defines a constant family
over an arbitrary base, including an empty base. -/
@[expose] def constant (P : Type*) [TopologicalSpace P] (h : F ≃ₜ F)
    (hzero : h 0 = 0) : TopologicalHomeomorphismFamily P F := by
  let e : (P × F) ≃ₜ (P × F) :=
    { toFun := fun z => (z.1, h z.2)
      invFun := fun z => (z.1, h.symm z.2)
      left_inv := fun z => Prod.ext rfl (h.symm_apply_apply z.2)
      right_inv := fun z => Prod.ext rfl (h.apply_symm_apply z.2)
      continuous_toFun := continuous_fst.prodMk (h.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (h.symm.continuous.comp continuous_snd) }
  exact ⟨e, ⟨fun _ => rfl, fun p => Prod.ext rfl hzero⟩⟩

/-- A constant family uses exactly the supplied original fibre homeomorphism. -/
theorem constant_apply (P : Type*) [TopologicalSpace P] (h : F ≃ₜ F)
    (hzero : h 0 = 0) (z : P × F) :
    (constant P h hzero).homeomorph z = (z.1, h z.2) := rfl

/-- Pulling a constant family back changes only its parameter space. -/
theorem pullback_constant (f : C(Q, P)) (h : F ≃ₜ F) (hzero : h 0 = 0) :
    pullback f (constant P h hzero) = constant Q h hzero := by
  apply ext
  intro z
  rfl

end TopologicalHomeomorphismFamily

end Smoothability
