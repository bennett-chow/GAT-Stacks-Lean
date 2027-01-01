/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import Anticanonical

/-! # Extending a rational section on the actual normal model

The pole-prime argument is the one in the incoming geometry library.
Here the order may be strictly positive at a prime of the trivialization.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open DifferentialGeometry.PDE.RicciFlow
open private chart_normal pole_prime vanishing_test from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcartier

namespace MMPCheck.Projective

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

private theorem germ_order (x : X) (hx : Order.coheight x = 1)
    (a : X.presheaf.stalk x) (ha : algebraMap _ X.functionField a ≠ 0) :
    0 ≤ Scheme.ord (X := X) (algebraMap _ X.functionField a) x := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  apply (Scheme.le_ord_iff hx ha).mpr
  have h : a ≠ 0 := by rintro rfl; exact ha (map_zero _)
  exact Ring.ordFrac_ge_one_of_ne_zero h

private theorem affine_regular {V : X.Opens} [Nonempty V] (hV : IsAffineOpen V)
    [IsIntegrallyClosed Γ(X, V)] (u : X.functionField) (hu : u ≠ 0)
    (ho : ∀ x ∈ V, Order.coheight x = 1 → 0 ≤ Scheme.ord u x) :
    ∃ a : Γ(X, V), X.germToFunctionField V a = u := by
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  by_contra h
  obtain ⟨P, g, d, hP, hh, hg, hg', hd, he⟩ := pole_prime Γ(X, V) X.functionField u h
  let q : Spec Γ(X, V) := ⟨P, hP⟩
  let x : V := hV.isoSpec.inv q
  have hx : hV.primeIdealOf x = q :=
    (Scheme.Hom.comp_apply hV.isoSpec.inv hV.isoSpec.hom q).symm.trans
      (congrArg (fun f : Spec Γ(X, V) ⟶ Spec Γ(X, V) => f q) hV.isoSpec.inv_hom_id)
  have h₁ : Order.coheight x.val = 1 := by
    rw [← hV.fromSpec_primeIdealOf x, hx]
    exact (coheight_eq_of_isOpenImmersion (x := q) hV.fromSpec).trans
      ((idealHeight_eq_coheight _ q).symm.trans hh)
  have hd' : d ≠ 0 := by rintro rfl; exact hd P.zero_mem
  have hod := (vanishing_test hV x h₁ d hd').mpr (by rw [hx]; exact hd)
  have hne : X.germToFunctionField V g ≠ 0 :=
    (map_ne_zero_iff (X.germToFunctionField V).hom (X.germToFunctionField_injective V)).mpr hg'
  have hgn : 0 ≤ Scheme.ord (X := X) (X.germToFunctionField V g) x.val := by
    rw [← X.algebraMap_germ_eq_germToFunctionField x.property] at hne ⊢
    exact germ_order x.val h₁ _ hne
  change X.germToFunctionField V d = X.germToFunctionField V g * u at he
  rw [he, Scheme.ord_mul hne hu] at hod
  have hgu := (le_add_of_nonneg_right (ho x.val x.property h₁)).trans hod.le
  exact (vanishing_test hV x h₁ g hg').mp (le_antisymm hgu hgn) (by rw [hx]; exact hg)

/-- Read a regular section in a local Cartier equation at the prime. -/
theorem section_prime_order {A : X → ℤ} {s : X.functionField} (hs : s ≠ 0)
    {x : X} (hx : Order.coheight x = 1) (he : ∃ d, LocalEquation A x d)
    (h : s ∈ cartierStalk A x) : 0 ≤ Scheme.ord s x + A x := by
  obtain ⟨d, hd⟩ := he
  obtain ⟨a, ha⟩ := h d hd
  obtain ⟨hd', V, hv, ho⟩ := hd
  have hn : algebraMap _ X.functionField a ≠ 0 := ha.symm ▸ mul_ne_zero hs hd'
  have hn' := germ_order x hx a hn
  rwa [ha, Scheme.ord_mul hs hd', ho x hv hx] at hn'

/-- Recover every stalk coefficient on the entire inverse image. The order
test is needed only at the prime divisors of the prescribed open. -/
theorem extend_section {A : X → ℤ} {s : X.functionField} (hs : s ≠ 0)
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (U : X.Opens)
    (ho : ∀ x ∈ U, Order.coheight x = 1 → 0 ≤ Scheme.ord s x + A x) :
    ∀ x ∈ U, s ∈ cartierStalk A x := by
  intro x hx d hd
  obtain ⟨hd', W, hw, he⟩ := hd
  obtain ⟨V, hV, hv, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U ⊓ W from ⟨hx, hw⟩)
  have : Nonempty V := ⟨⟨x, hv⟩⟩
  have : IsIntegrallyClosed Γ(X, V) := chart_normal X V hV (fun y _ => hn y)
  have hm (y : X) (hy : y ∈ V) (hp : Order.coheight y = 1) :
      0 ≤ Scheme.ord (s * d) y := by
    rw [Scheme.ord_mul hs hd', he y (hsub hy).2 hp]
    exact ho y (hsub hy).1 hp
  obtain ⟨a, ha⟩ := affine_regular hV _ (mul_ne_zero hs hd') hm
  exact ⟨X.presheaf.germ V x hv a, (X.algebraMap_germ_eq_germToFunctionField hv a).trans ha⟩

end MMPCheck.Projective
end
