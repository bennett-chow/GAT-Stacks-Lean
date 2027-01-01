/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import RicciFlow.Algebra.PureSubgroup
import Mathlib.GroupTheory.Torsion

/-!
# The direct-product and torsion consequences of a pure-kernel splitting

The kernel summand below is the actual kernel of the given homomorphism. The geometric
application must still identify this kernel with relative homology and prove its purity.
-/

namespace AddMonoidHom

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A chosen homomorphic section gives the concrete decomposition into kernel and quotient. -/
def kerProdEquivOfSection (f : A →+ B) (s : B →+ A)
    (hs : f.comp s = AddMonoidHom.id B) : f.ker × B ≃+ A where
  toFun x := x.1 + s x.2
  invFun a := (⟨a - s (f a), by
    change f (a - s (f a)) = 0
    have h := congrArg (fun h : B →+ B => h (f a)) hs
    simpa only [comp_apply, id_apply, map_sub, sub_eq_zero] using h.symm⟩, f a)
  left_inv x := by
    have h : f (s x.2) = x.2 := congrArg (fun h : B →+ B => h x.2) hs
    apply Prod.ext
    · apply Subtype.ext
      simp only [map_add, show f x.1 = 0 from x.1.property, zero_add, h]
      exact add_sub_cancel_right _ _
    · simp only [map_add, show f x.1 = 0 from x.1.property, zero_add, h]
  right_inv a := sub_add_cancel a (s (f a))
  map_add' x y := by
    change (x.1 + y.1 : A) + s (x.2 + y.2) = (x.1 + s x.2) + (y.1 + s y.2)
    rw [map_add]
    abel

/-- The first factor of the splitting is precisely the original kernel inclusion. -/
@[simp]
theorem kerProdEquivOfSection_apply_left (f : A →+ B) (s : B →+ A)
    (hs : f.comp s = AddMonoidHom.id B) (k : f.ker) :
    f.kerProdEquivOfSection s hs (k, 0) = (k : A) := by
  simp [kerProdEquivOfSection]

/-- Applying the quotient map to the splitting gives its second coordinate. -/
@[simp]
theorem kerProdEquivOfSection_apply_quotient (f : A →+ B) (s : B →+ A)
    (hs : f.comp s = AddMonoidHom.id B) (x : f.ker × B) :
    f (f.kerProdEquivOfSection s hs x) = x.2 := by
  have h : f (s x.2) = x.2 := congrArg (fun h : B →+ B => h x.2) hs
  simpa [kerProdEquivOfSection, show f x.1 = 0 from x.1.property] using h

end AddMonoidHom

namespace AddEquiv

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Restrict an additive equivalence to the actual torsion subgroups. -/
def torsionCongr (e : A ≃+ B) : AddCommGroup.torsion A ≃+ AddCommGroup.torsion B :=
  (e.addSubgroupMap (AddCommGroup.torsion A)).trans (addSubgroupCongr e.map_torsion)

end AddEquiv

namespace AddMonoidHom

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A pure-kernel surjection with finitely generated quotient splits on torsion. -/
theorem nonempty_torsion_equiv_prod_of_pure_kernel [AddGroup.FG B]
    (f : A →+ B) (hf : Function.Surjective f) (hpure : f.ker.IsPure) :
    Nonempty (AddCommGroup.torsion A ≃+
      AddCommGroup.torsion f.ker × AddCommGroup.torsion B) := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_pure_kernel hf hpure
  have hprod : AddCommGroup.torsion (f.ker × B) =
      (AddCommGroup.torsion f.ker).prod (AddCommGroup.torsion B) := by
    ext x
    exact IsOfFinAddOrder.prod_iff
  exact ⟨((f.kerProdEquivOfSection s hs).symm.torsionCongr.trans
    (AddEquiv.addSubgroupCongr hprod)).trans
      ((AddCommGroup.torsion f.ker).prodEquiv (AddCommGroup.torsion B))⟩

/-- Algebraic consumer of the still-geometric identification of kernel and quotient torsion. -/
theorem nonempty_torsion_equiv_double_of_pure_kernel [AddGroup.FG B]
    (f : A →+ B) (hf : Function.Surjective f) (hpure : f.ker.IsPure)
    (e : AddCommGroup.torsion f.ker ≃+ AddCommGroup.torsion B) :
    Nonempty (AddCommGroup.torsion A ≃+
      AddCommGroup.torsion B × AddCommGroup.torsion B) := by
  obtain ⟨E⟩ := f.nonempty_torsion_equiv_prod_of_pure_kernel hf hpure
  exact ⟨E.trans (AddEquiv.prodCongr e (AddEquiv.refl _))⟩

end AddMonoidHom
