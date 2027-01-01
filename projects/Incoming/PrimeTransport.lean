/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import Anticanonical

/-! # Comparing stalks above a prime of the common target

A local map out of a valuation ring inside its fraction field cannot
strictly enlarge it while remaining local. This gives the coefficient
and frame order comparisons directly at the generic points of divisors.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open private normal_local_pid from CanonicalOrder
open private iso_stalk_order from IsoPrimeOrder

namespace MMPCheck.Projective

private theorem valuation_bijective {A B K L : Type*}
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [ValuationRing A]
    [Field K] [Field L] [Algebra A K] [Algebra B L] [IsFractionRing A K] [IsFractionRing B L]
    (i : A →+* B) [IsLocalHom i] (e : K ≃+* L)
    (h : ∀ a, e (algebraMap A K a) = algebraMap B L (i a)) :
    Function.Bijective i := by
  refine ⟨fun a b hab => IsFractionRing.injective A K
    (e.injective (by rw [h, h, hab])), ?_⟩
  intro b
  by_cases hb : b = 0
  · exact ⟨0, (map_zero i).trans hb.symm⟩
  let v := algebraMap B L b
  have hv : v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hb
  rcases ValuationRing.isInteger_or_isInteger A (e.symm v) with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨a, IsFractionRing.injective B L (by rw [← h, ha, e.apply_symm_apply])⟩
  have hmul : i a * b = 1 := by
    apply IsFractionRing.injective B L
    rw [map_mul, ← h, ha, map_inv₀, e.apply_symm_apply, map_one]
    exact inv_mul_cancel₀ hv
  have hu : IsUnit (i a) := isUnit_of_mul_isUnit_left (hmul.symm ▸ isUnit_one)
  have ha' : IsUnit a := (isUnit_map_iff i a).mp hu
  refine ⟨↑ha'.unit⁻¹, hu.mul_right_inj.mp ?_⟩
  rw [hmul, ← map_mul, ha'.mul_val_inv, map_one]

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- All points above a normal height-one point have the same stalk and
orders, using only the specified birational field identification. -/
theorem transport_at_prime (p : X ⟶ Y) (e : Y.functionField ≃+* X.functionField)
    (he : respects_stalks p e) (x : X) (hy : Order.coheight (p x) = 1)
    (hn : IsIntegrallyClosed (Y.presheaf.stalk (p x))) :
    Order.coheight x = 1 ∧ Function.Bijective (p.stalkMap x) ∧
      ∀ a : Y.functionField, a ≠ 0 → Scheme.ord (e a) x = Scheme.ord a (p x) := by
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk (p x)) := krullDimLE_of_coheight_le hy.le
  have : IsPrincipalIdealRing (Y.presheaf.stalk (p x)) := normal_local_pid _
  have hb := valuation_bijective (p.stalkMap x).hom e (he x)
  let i := RingEquiv.ofBijective (p.stalkMap x).hom hb
  have hx : Order.coheight x = 1 := by
    have h := ringKrullDim_eq_of_ringEquiv i
    rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
    exact (WithBot.coe_eq_coe.mp h).symm.trans hy
  refine ⟨hx, hb, ?_⟩
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have h (b : Y.presheaf.stalk (p x)) :
      X.ordHom x hx (e (algebraMap (Y.presheaf.stalk (p x)) Y.functionField b)) =
        Y.ordHom (p x) hy (algebraMap (Y.presheaf.stalk (p x)) Y.functionField b) := by
    rw [he x b]
    exact iso_stalk_order (K := Y.functionField) (L := X.functionField) i b
  intro a _
  obtain ⟨b, c, _, rfl⟩ := IsFractionRing.div_surjective (Y.presheaf.stalk (p x)) a
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx, Scheme.ord_eq_ordHom_of_coheight_eq_one hy,
    map_div₀, map_div₀, map_div₀, h b, h c]

end MMPCheck.Projective
end
