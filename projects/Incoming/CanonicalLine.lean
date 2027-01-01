/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the rational canonical line in the incoming proof.
-/
import ExteriorCoefficient
import CanonicalOrder
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-! # The canonical divisor from the top exterior power at each prime

For a model with field identified with K, map the exterior power of the
local differentials to the field of the model in the given rational frame.
Its image is the lattice of coefficients of regular top forms. The divisor
of the frame is computed by writing it relative to a local generator.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential

namespace MMPCheck.Projective

variable {M : Scheme.{0}} [IsIntegral M] {K : Type*} [Field K] [Algebra ℂ K]
    {n : ℕ} (s : M ⟶ Spec (CommRingCat.of ℂ)) (e : K ≃+* M.functionField)
    (he : ∀ z : ℂ, e (algebraMap ℂ K z) =
      M.presheaf.germ ⊤ (genericPoint M) (by simp) (baseSection s z))
    (Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K))

include he in
private lemma stalk_tower (x : M) :
    letI : Algebra ℂ (M.presheaf.stalk x) :=
      ((M.presheaf.germ ⊤ x (by simp)).hom.comp (baseSection s)).toAlgebra
    letI : Algebra (M.presheaf.stalk x) K :=
      (e.symm.toRingHom.comp (algebraMap (M.presheaf.stalk x) M.functionField)).toAlgebra
    IsScalarTower ℂ (M.presheaf.stalk x) K := by
  let : Algebra ℂ (M.presheaf.stalk x) :=
    ((M.presheaf.germ ⊤ x (by simp)).hom.comp (baseSection s)).toAlgebra
  let : Algebra (M.presheaf.stalk x) K :=
    (e.symm.toRingHom.comp (algebraMap (M.presheaf.stalk x) M.functionField)).toAlgebra
  have : Nonempty (⊤ : M.Opens) := ⟨⟨x, by simp⟩⟩
  apply IsScalarTower.of_algebraMap_eq
  intro z
  apply e.injective
  rw [he]
  change _ = e (e.symm (algebraMap (M.presheaf.stalk x) M.functionField
    (M.presheaf.germ ⊤ x (by simp) (baseSection s z))))
  rw [RingEquiv.apply_symm_apply, M.algebraMap_germ_eq_germToFunctionField]

/-- The image of the actual exterior power. Work with its image so torsion
in the local differentials cannot contribute additional rational coefficients. -/
def topDifferentialImage (x : M) : Submodule (M.presheaf.stalk x) M.functionField := by
  let A := M.presheaf.stalk x
  let : Algebra ℂ A := ((M.presheaf.germ ⊤ x (by simp)).hom.comp (baseSection s)).toAlgebra
  let : Algebra A K := (e.symm.toRingHom.comp (algebraMap A M.functionField)).toAlgebra
  let E : K ≃ₐ[A] M.functionField := { e with commutes' := fun _ => e.apply_symm_apply _ }
  let : IsScalarTower ℂ A K := stalk_tower s e he x
  exact LinearMap.range (exteriorCoefficient A Q E)

/-- A tuple of local functions is differentiated after transport to K.
The resulting coefficients generate the image as a module over the stalk. -/
theorem top_differential_image (x : M) :
    topDifferentialImage s e he Q x =
      Submodule.span (M.presheaf.stalk x) (Set.range (fun u : Fin n → M.presheaf.stalk x =>
        e (Q.det fun j => D ℂ K
          (e.symm (algebraMap (M.presheaf.stalk x) M.functionField (u j)))))) := by
  let A := M.presheaf.stalk x
  let : Algebra ℂ A := ((M.presheaf.germ ⊤ x (by simp)).hom.comp (baseSection s)).toAlgebra
  let : Algebra A K := (e.symm.toRingHom.comp (algebraMap A M.functionField)).toAlgebra
  let E : K ≃ₐ[A] M.functionField := { e with commutes' := fun _ => e.apply_symm_apply _ }
  let : IsScalarTower ℂ A K := stalk_tower s e he x
  exact exterior_coefficient_range A Q E

variable [IsLocallyNoetherian M]

/-- At each prime, if g times the rational form generates the top lattice,
the rational form has coefficient g⁻¹ in this trivialization. -/
def IsCanonicalDivisorOf (D₀ : AlgebraicCycle M ℤ) : Prop :=
  D₀.IsWeilDivisor ∧ ∀ x : M, Order.coheight x = 1 →
    ∃ g : M.functionField, g ≠ 0 ∧
      topDifferentialImage s e he Q x = Submodule.span (M.presheaf.stalk x) {g} ∧
      D₀ x = Scheme.ord g⁻¹ x

/-- Compare the geometric definition via a local generator with the order
of the nonzero rational minors, independently of all choices of generator. -/
theorem canonical_divisor_iff [LocallyOfFiniteType s]
    (hn : ∀ x : M, IsIntegrallyClosed (M.presheaf.stalk x)) (D₀ : AlgebraicCycle M ℤ) :
    IsCanonicalDivisorOf s e he Q D₀ ↔ D₀.IsWeilDivisor ∧
      ∀ x : M, Order.coheight x = 1 → D₀ x = canonicalOrderAt x
        (fun u : Fin n → M.presheaf.stalk x => e (Q.det fun j =>
          D ℂ K (e.symm (algebraMap (M.presheaf.stalk x) M.functionField (u j))))) := by
  unfold IsCanonicalDivisorOf
  refine and_congr_right fun _ => forall_congr' fun x => forall_congr' fun hx => ?_
  obtain ⟨g, hg, hspan, hord⟩ := canonical_order_at_prime s e he Q x hx (hn x)
  have hspan := (top_differential_image s e he Q x).trans hspan
  constructor
  · rintro ⟨r, hr, hrspan, hrval⟩
    obtain ⟨u, hu⟩ := Submodule.span_singleton_eq_span_singleton.mp
      (hspan.symm.trans hrspan)
    have : Ring.KrullDimLE 1 (M.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
    have hnz := (u.isUnit.map (algebraMap (M.presheaf.stalk x) M.functionField)).ne_zero
    have hz := (Scheme.ord_eq_iff (X := M) hx hnz (n := 0)).mpr
      (Ring.ordFrac_of_isUnit u.isUnit)
    change u.val • g = r at hu
    rw [Algebra.smul_def] at hu
    have hinv : g⁻¹ = algebraMap (M.presheaf.stalk x) M.functionField u.val * r⁻¹ := by
      rw [← hu, mul_inv, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
    rw [hrval, ← hord, hinv, Scheme.ord_mul hnz (inv_ne_zero hr), hz, zero_add]
  · exact fun h => ⟨g, hg, hspan, h.trans hord.symm⟩

end MMPCheck.Projective
end
