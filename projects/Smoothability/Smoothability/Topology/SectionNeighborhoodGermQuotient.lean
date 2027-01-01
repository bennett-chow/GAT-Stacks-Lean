/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SectionNeighborhoodGerm
public import Mathlib.Data.Quot
public import Mathlib.Algebra.Group.Defs

/-! # Quotients of actual section-neighborhood equivalences

The quotient identifies precisely the proved equality relation on actual
section-neighborhood representatives. Identity, inverse and heterogeneous
composition descend through the corresponding congruence theorems.

Automorphism germs form a group. Its multiplication order agrees with
`Homeomorph`: the representative for `f * g` applies `g` first and `f` second.
There is no global point-evaluation map on germs, no choice of representative,
and no classifying-space or stable microbundle assertion in this construction.
-/

public section
noncomputable section

open Set Filter Topology

namespace Smoothability

variable {B X Y Z W : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- Actual section-neighborhood equivalences modulo agreement on an open
neighborhood of the entire fixed section, retaining the fixed original maps. -/
@[expose] def SectionNeighborhoodGerm (iX : C(B, X)) (pX : C(X, B))
    (iY : C(B, Y)) (pY : C(Y, B)) : Type _ :=
  Quotient (SectionNeighborhoodEquiv.germSetoid
    (iX := iX) (pX := pX) (iY := iY) (pY := pY))

namespace SectionNeighborhoodGerm

variable {iX : C(B, X)} {pX : C(X, B)} {iY : C(B, Y)} {pY : C(Y, B)}
  {iZ : C(B, Z)} {pZ : C(Z, B)} {iW : C(B, W)} {pW : C(W, B)}

/-- The germ of a concrete original section-neighborhood equivalence. -/
@[expose] def mk (e : SectionNeighborhoodEquiv iX pX iY pY) :
    SectionNeighborhoodGerm iX pX iY pY := Quotient.mk _ e

/-- Quotient equality is exactly the proved actual open-neighborhood relation. -/
theorem mk_eq_mk_iff (e d : SectionNeighborhoodEquiv iX pX iY pY) :
    mk e = mk d ↔ SectionNeighborhoodEquiv.GermEq e d := Quotient.eq

/-- Equivalently, representatives agree in the existing neighborhood filter of
the range of the original section; no further identifications are introduced. -/
theorem mk_eq_mk_iff_eventuallyEq (e d : SectionNeighborhoodEquiv iX pX iY pY) :
    mk e = mk d ↔ e.chart =ᶠ[𝓝ˢ (range iX)] d.chart :=
  (mk_eq_mk_iff e d).trans (SectionNeighborhoodEquiv.germEq_iff_eventuallyEq e d)

/-- Every germ has a genuine original neighborhood representative. -/
theorem mk_surjective : Function.Surjective
    (mk : SectionNeighborhoodEquiv iX pX iY pY → SectionNeighborhoodGerm iX pX iY pY) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro e
  exact ⟨e, rfl⟩

/-- The identity germ on the original total space with its fixed section and projection. -/
@[expose] def refl (i : C(B, X)) (p : C(X, B)) : SectionNeighborhoodGerm i p i p :=
  mk (SectionNeighborhoodEquiv.refl i p)

/-- Inversion descends through actual equality of section-neighborhood germs. -/
@[expose] def symm : SectionNeighborhoodGerm iX pX iY pY →
    SectionNeighborhoodGerm iY pY iX pX :=
  Quotient.map SectionNeighborhoodEquiv.symm
    (fun _ _ h => SectionNeighborhoodEquiv.GermEq.symm_congr h)

/-- Compose heterogeneous germs in forward order: first the left germ, then the right germ. -/
@[expose] def trans : SectionNeighborhoodGerm iX pX iY pY →
    SectionNeighborhoodGerm iY pY iZ pZ → SectionNeighborhoodGerm iX pX iZ pZ :=
  Quotient.map₂ SectionNeighborhoodEquiv.trans
    (fun _ _ he _ _ hf => SectionNeighborhoodEquiv.GermEq.trans_congr he hf)

/-- The quotient inverse is represented by the actual inverse neighborhood map. -/
@[simp] theorem symm_mk (e : SectionNeighborhoodEquiv iX pX iY pY) :
    symm (mk e) = mk e.symm := rfl

/-- Quotient composition is represented by the actual intersection-restricted composition. -/
@[simp] theorem trans_mk (e : SectionNeighborhoodEquiv iX pX iY pY)
    (f : SectionNeighborhoodEquiv iY pY iZ pZ) :
    trans (mk e) (mk f) = mk (e.trans f) := rfl

/-- The identity is a left unit for quotient composition. -/
@[simp] theorem refl_trans (e : SectionNeighborhoodGerm iX pX iY pY) :
    trans (refl iX pX) e = e := by
  refine Quotient.inductionOn e ?_
  intro a
  exact Quotient.sound (SectionNeighborhoodEquiv.refl_trans_germ a)

/-- The identity is a right unit for quotient composition. -/
@[simp] theorem trans_refl (e : SectionNeighborhoodGerm iX pX iY pY) :
    trans e (refl iY pY) = e := by
  refine Quotient.inductionOn e ?_
  intro a
  exact Quotient.sound (SectionNeighborhoodEquiv.trans_refl_germ a)

/-- Heterogeneous composition of section-neighborhood germs is associative. -/
theorem trans_assoc (e : SectionNeighborhoodGerm iX pX iY pY)
    (f : SectionNeighborhoodGerm iY pY iZ pZ) (g : SectionNeighborhoodGerm iZ pZ iW pW) :
    trans (trans e f) g = trans e (trans f g) := by
  refine Quotient.inductionOn₃ e f g ?_
  intro a b c
  exact Quotient.sound (SectionNeighborhoodEquiv.trans_assoc_germ a b c)

/-- A germ followed by its inverse is the identity on the original source object. -/
@[simp] theorem trans_symm (e : SectionNeighborhoodGerm iX pX iY pY) :
    trans e (symm e) = refl iX pX := by
  refine Quotient.inductionOn e ?_
  intro a
  exact Quotient.sound (SectionNeighborhoodEquiv.trans_symm_germ a)

/-- The inverse followed by its germ is the identity on the original target object. -/
@[simp] theorem symm_trans (e : SectionNeighborhoodGerm iX pX iY pY) :
    trans (symm e) e = refl iY pY := by
  refine Quotient.inductionOn e ?_
  intro a
  exact Quotient.sound (SectionNeighborhoodEquiv.symm_trans_germ a)

/-- Inversion of germs is involutive. -/
@[simp] theorem symm_symm (e : SectionNeighborhoodGerm iX pX iY pY) : symm (symm e) = e := by
  refine Quotient.inductionOn e ?_
  intro a
  exact Quotient.sound (SectionNeighborhoodEquiv.symm_symm_germ a)

/-- Inversion reverses the order of heterogeneous quotient composition. -/
theorem trans_symm_reverse (e : SectionNeighborhoodGerm iX pX iY pY)
    (f : SectionNeighborhoodGerm iY pY iZ pZ) :
    symm (trans e f) = trans (symm f) (symm e) := by
  refine Quotient.inductionOn₂ e f ?_
  intro a b
  exact Quotient.sound (SectionNeighborhoodEquiv.trans_symm_reverse_germ a b)

/-- Automorphism germs form a group in the same multiplication order as homeomorphisms:
`f * g` applies `g` first, then `f`, on the actual compatible representative neighborhoods. -/
instance automorphismGroup (i : C(B, X)) (p : C(X, B)) :
    Group (SectionNeighborhoodGerm i p i p) where
  mul f g := trans g f
  mul_assoc f g h := (trans_assoc h g f).symm
  one := refl i p
  one_mul f := trans_refl f
  mul_one f := refl_trans f
  inv := symm
  inv_mul_cancel := trans_symm

/-- The group identity is the actual original identity germ. -/
theorem one_eq_refl (i : C(B, X)) (p : C(X, B)) :
    (1 : SectionNeighborhoodGerm i p i p) = refl i p := rfl

/-- Multiplication uses the homeomorphism convention, reversing forward `trans` order. -/
theorem mul_eq_trans {i : C(B, X)} {p : C(X, B)}
    (f g : SectionNeighborhoodGerm i p i p) : f * g = trans g f := rfl

/-- Group inversion is the descended original inverse neighborhood map. -/
theorem inv_eq_symm {i : C(B, X)} {p : C(X, B)}
    (f : SectionNeighborhoodGerm i p i p) : f⁻¹ = symm f := rfl

/-- The group product has the actual composed representative in homeomorphism order. -/
theorem mk_mul {i : C(B, X)} {p : C(X, B)}
    (e d : SectionNeighborhoodEquiv i p i p) : mk e * mk d = mk (d.trans e) := rfl

/-- The group inverse has the actual inverse representative. -/
theorem mk_inv {i : C(B, X)} {p : C(X, B)} (e : SectionNeighborhoodEquiv i p i p) :
    (mk e)⁻¹ = mk e.symm := rfl

end SectionNeighborhoodGerm
end Smoothability
