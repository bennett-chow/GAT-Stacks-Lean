/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation. The stalk and local PID arguments are adapted
from Peng Lu's finite_local and curve_local_pid in the #2176 handoff.
-/
import FieldComparison
import DifferentialLattice
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # The coefficient of a rational top form at a divisor

Compute the canonical order by the minimum of the orders of the nonzero
differential minors. The minimum is realized by a tuple of local functions,
both on the variety and on a model with the transported rational frame.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing KaehlerDifferential

namespace MMPCheck.Projective

variable {M : Scheme.{0}}

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

private lemma essentially_finite_stalk (s : M ⟶ Sℂ) [LocallyOfFiniteType s] (x : M) :
    ((M.presheaf.germ ⊤ x (by simp)).hom.comp (baseSection s)).EssFiniteType := by
  let R := CommRingCat.of ℂ
  let u := ((Spec R).presheaf.germ ⊤ (s x) trivial).hom.comp (Scheme.ΓSpecIso R).inv.hom
  have h : (M.presheaf.germ ⊤ x (by simp)).hom.comp (baseSection s) =
      (s.stalkMap x).hom.comp u := by
    apply RingHom.ext
    intro z
    exact (s.germ_stalkMap_apply ⊤ x trivial ((Scheme.ΓSpecIso R).inv z)).symm
  have hu : Function.Surjective u := by
    have he : s x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    unfold u
    rw [he]
    intro y
    refine ⟨(stalkClosedPointIso R).hom y, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso R).hom).injective
    change ((Spec R).presheaf.germ ⊤ (IsLocalRing.closedPoint ℂ) trivial ≫
      (stalkClosedPointIso R).hom) ((Scheme.ΓSpecIso R).inv _) = _
    rw [germ_stalkClosedPointIso_hom]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id _
  rw [h]
  exact (RingHom.FiniteType.of_surjective u hu).essFiniteType.comp
    (LocallyOfFiniteType.stalkMap s x)

private lemma normal_local_pid (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Ring.KrullDimLE 1 R] :
    IsPrincipalIdealRing R := by
  have hd : Ring.DimensionLEOne R :=
    ⟨fun {_} => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹Ring.KrullDimLE 1 R› _⟩
  have : IsDedekindDomain R :=
    (isDedekindDomain_iff R (FractionRing R)).mpr
      ⟨inferInstance, inferInstance, hd, (isIntegrallyClosed_iff (FractionRing R)).mp
        inferInstance⟩
  infer_instance

variable [IsIntegral M] [IsLocallyNoetherian M] {ι : Type*}

/-- If the wedge of a tuple of local differentials is δ times the given
rational form, its order is ord(δ) plus the order of the form. -/
def canonicalOrderAt (x : M) (δ : (ι → M.presheaf.stalk x) → M.functionField) : ℤ :=
  -sInf {n : ℤ | ∃ u, δ u ≠ 0 ∧ Scheme.ord (δ u) x = n}

/-- The tuple that generates the local lattice realizes the minimum.
Its inverse coefficient has the order of the rational form. -/
theorem order_of_generating_tuple (x : M) (hx : Order.coheight x = 1)
    (δ : (ι → M.presheaf.stalk x) → M.functionField)
    (a : ι → M.presheaf.stalk x) (ha : δ a ≠ 0)
    (span : Submodule.span (M.presheaf.stalk x) (Set.range δ) =
      Submodule.span (M.presheaf.stalk x) {δ a}) :
    Scheme.ord (δ a)⁻¹ x = canonicalOrderAt x δ := by
  let R := M.presheaf.stalk x
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
  have least : IsLeast {n : ℤ | ∃ u, δ u ≠ 0 ∧ Scheme.ord (δ u) x = n}
      (Scheme.ord (δ a) x) := by
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hm : δ u ∈ Submodule.span R {δ a} := by
      rw [← span]
      exact Submodule.subset_span (Set.mem_range_self u)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hn : c ≠ 0 := by
      rintro rfl
      exact hu (hc.symm.trans (zero_smul _ _))
    apply (Scheme.ord_le_ord_iff hx hx ha hu).mpr
    rw [← hc]
    exact Ring.ordFrac_le_smul (R := R) c (by simpa using hn) (δ a)
  unfold canonicalOrderAt
  rw [least.csInf_eq]
  apply eq_neg_of_add_eq_zero_left
  rw [← Scheme.ord_mul (inv_ne_zero ha) ha, inv_mul_cancel₀ ha]
  exact (Scheme.ord_eq_iff hx one_ne_zero).mpr (map_one _)

variable [Fintype ι] [DecidableEq ι]

/-- Use the actual stalk of a normal variety of finite type over ℂ. The
rational frame may come from the same variety or a birational model. -/
theorem canonical_order_at_prime {K : Type*} [Field K] [Algebra ℂ K]
    (s : M ⟶ Sℂ) [LocallyOfFiniteType s] (e : K ≃+* M.functionField)
    (he : ∀ z : ℂ, e (algebraMap ℂ K z) =
      M.presheaf.germ ⊤ (genericPoint M) (by simp) (baseSection s z))
    (Q : Module.Basis ι K (KaehlerDifferential ℂ K))
    (x : M) (hx : Order.coheight x = 1) (hn : IsIntegrallyClosed (M.presheaf.stalk x)) :
    let A := M.presheaf.stalk x
    let δ := fun u : ι → A => e (Q.det fun j => D ℂ K
      (e.symm (algebraMap A M.functionField (u j))))
    ∃ g : M.functionField, g ≠ 0 ∧
      Submodule.span A (Set.range δ) = Submodule.span A {g} ∧
      Scheme.ord g⁻¹ x = canonicalOrderAt x δ := by
  intro A δ
  have : Ring.KrullDimLE 1 A := krullDimLE_of_coheight_le hx.le
  have : IsPrincipalIdealRing A := normal_local_pid A
  let : Algebra ℂ A := ((M.presheaf.germ ⊤ x (by simp)).hom.comp (baseSection s)).toAlgebra
  have : Algebra.EssFiniteType ℂ A := essentially_finite_stalk s x
  let : Algebra A K := (e.symm.toRingHom.comp (algebraMap A M.functionField)).toAlgebra
  let E : M.functionField ≃ₐ[A] K := { e.symm with commutes' := fun _ => rfl }
  have := IsFractionRing.of_algEquiv E
  have : Nonempty (⊤ : M.Opens) := ⟨⟨x, by simp⟩⟩
  have : IsScalarTower ℂ A K := by
    apply IsScalarTower.of_algebraMap_eq
    intro z
    apply e.injective
    rw [he]
    change _ = e (e.symm (algebraMap (M.presheaf.stalk x) M.functionField
      (M.presheaf.germ ⊤ x (by simp) (baseSection s z))))
    rw [RingEquiv.apply_symm_apply, M.algebraMap_germ_eq_germToFunctionField]
  obtain ⟨a, ha, hspan⟩ := differential_lattice A Q e (fun y => e.apply_symm_apply _)
  exact ⟨δ a, ha, hspan, order_of_generating_tuple x hx δ a ha hspan⟩

end MMPCheck.Projective
end
