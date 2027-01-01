/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Lifting a specialized root on the good parameter set

The resultant excludes multiple roots. A single denominator r, chosen
independently of the specialization, gives the lift. This includes the
degree-one case and allows arbitrary branch behavior where r vanishes.
-/

open Polynomial

namespace MMPCheck

private theorem specialized_resultant {R L : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Field L] [CharZero L] (q : R[X]) (hm : q.Monic) (φ : R →+* L) :
    resultant (q.map φ) (q.map φ).derivative = φ (resultant q q.derivative) := by
  rw [natDegree_derivative, natDegree_derivative, hm.natDegree_map, derivative_map,
    resultant_map_map]

/-- Under a characteristic-zero specialization the derivative of a monic
polynomial has the expected degree. Thus the same resultant detects every
multiple root, including under noninjective specializations. -/
theorem simple_specialization {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {K : Type*} [Field K] [CharZero K] (ι : R →+* K) (q : R[X]) (hm : q.Monic)
    (hgen : (q.map ι).Separable) :
    let D := resultant q q.derivative
    D ≠ 0 ∧ ∀ {k : Type*} [Field k] [CharZero k] (ψ : R →+* k), ψ D ≠ 0 →
      (q.map ψ).Separable := by
  intro D
  constructor
  · intro e
    have h := resultant_ne_zero _ _ (separable_def _ |>.mp hgen)
    apply h
    rw [specialized_resultant q hm]
    change ι D = 0
    rw [e, map_zero]
  intro k _ _ ψ hψ
  rw [separable_def]
  by_contra hc
  apply hψ
  change ψ (resultant q q.derivative) = 0
  rw [← specialized_resultant q hm ψ, resultant_eq_zero_iff]
  exact ⟨Or.inl (hm.map ψ).ne_zero, hc⟩

variable {k R A : Type*} [Field k] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra k R] [Algebra k A] [Algebra R A]
    [IsScalarTower k R A] [Module.IsTorsionFree R A]

/-- For a root z of q at the specialization ψ, evaluate each polynomial
representing r x at z and divide by ψ(r). The minimal polynomial gives
well-definedness, and the same formula proves uniqueness. -/
theorem lift_specialized_root (b : A) (hb : IsIntegral R b) (r : R)
    (hs : ∀ x : A, ∃ p : R[X], aeval b p = algebraMap R A r * x)
    (ψ : R →ₐ[k] k) (hr : ψ r ≠ 0) (z : k)
    (hz : ((minpoly R b).map ψ.toRingHom).IsRoot z) :
    ∃! α : A →ₐ[k] k, (∀ t, α (algebraMap R A t) = ψ t) ∧ α b = z := by
  choose p hp using hs
  let ev := eval₂RingHom ψ.toRingHom z
  have hC (s : R) : ev (C s) = ψ s := eval₂_C ..
  have hX : ev X = z := eval₂_X ..
  have hq : ev (minpoly R b) = 0 := by
    rw [IsRoot.def, eval_map] at hz
    exact hz
  have rel (s t : R[X]) (e : aeval b s = aeval b t) : ev s = ev t := by
    have h := minpoly.isIntegrallyClosed_dvd hb (p := s - t) (by rw [map_sub, e, sub_self])
    have h' := map_dvd ev h
    rwa [hq, zero_dvd_iff, map_sub, sub_eq_zero] at h'
  let f (x : A) := ev (p x) / ψ r
  have hbase (s : R[X]) : f (aeval b s) = ev s := by
    have h := rel (p (aeval b s)) (C r * s) (by rw [hp, _root_.map_mul, aeval_C])
    unfold f
    rw [h, _root_.map_mul, hC, mul_div_cancel_left₀ _ hr]
  have hscalar (t : R) : f (algebraMap R A t) = ψ t := by
    simpa only [aeval_C, hC] using hbase (C t)
  have hmul (x y : A) : f (x * y) = f x * f y := by
    have h := rel (C r * p (x * y)) (p x * p y) (by
      rw [_root_.map_mul, aeval_C, hp, _root_.map_mul, hp, hp, mul_mul_mul_comm,
        mul_assoc])
    rw [_root_.map_mul, _root_.map_mul, hC] at h
    unfold f
    rw [div_mul_div_comm, ← h, mul_div_mul_left _ _ hr]
  have hadd (x y : A) : f (x + y) = f x + f y := by
    have h := rel (p (x + y)) (p x + p y) (by rw [hp, _root_.map_add, hp, hp, mul_add])
    unfold f
    rw [h, _root_.map_add, add_div]
  let α : A →ₐ[k] k :=
    { toFun := f
      map_zero' := by simpa only [map_zero] using hscalar 0
      map_one' := by simpa only [map_one] using hscalar 1
      map_mul' := hmul
      map_add' := hadd
      commutes' := fun t => by
        rw [IsScalarTower.algebraMap_apply k R A, hscalar, ψ.commutes] }
  refine ⟨α, ⟨hscalar, ?_⟩, ?_⟩
  · change f b = z
    simpa only [aeval_X, hX] using hbase X
  rintro β ⟨hβ, hbz⟩
  have e : β.toRingHom.comp (algebraMap R A) = ψ.toRingHom := RingHom.ext hβ
  apply AlgHom.ext
  intro x
  have h := hom_eval₂ (p x) (algebraMap R A) β.toRingHom b
  rw [e, show β.toRingHom b = z from hbz] at h
  change β (aeval b (p x)) = ev (p x) at h
  rw [hp, _root_.map_mul, hβ] at h
  change β x = ev (p x) / ψ r
  rw [← h, mul_div_cancel_left₀ _ hr]

end MMPCheck
