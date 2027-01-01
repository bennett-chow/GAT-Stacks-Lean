/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import CoordinateFiber
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

/-! # Clearing the common denominator of a projective point

A homogeneous relation of degree n scales by the n-th power of the
common denominator. This identifies the entire graded prime, including
its degree-zero part, with the homogeneous core of a kernel over R.
-/

open MvPolynomial
open scoped nonZeroDivisors

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R ι : Type} [CommRing R]

theorem homogeneous_eval_scale {K : Type} [CommRing K] (φ : R →+* K) (u : ι → K) (c : K)
    {p : MvPolynomial ι R} {n : ℕ} (hp : p.IsHomogeneous n) :
    p.eval₂ φ (fun i => c * u i) = c ^ n * p.eval₂ φ u := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hp.degree_eq_sum_deg_support hd]
  ac_rfl

/-- The equations of a projective point can be evaluated at coordinates in R. -/
theorem clear_coordinates {K : Type} [Field K] [Finite ι] [IsDomain R]
    [Algebra R K] [IsFractionRing R K]
    (u : ι → K) (P : HomogeneousIdeal (homogeneousSubmodule ι R))
    (hP : ∀ {n : ℕ} {p : MvPolynomial ι R}, p.IsHomogeneous n →
      (p ∈ P ↔ p.eval₂ (algebraMap R K) u = 0)) :
    ∃ a : ι → R, P = genericRelations a := by
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ u
  have H (i : ι) : ∃ a : R, algebraMap R K a = algebraMap R K c.val * u i := by
    rw [← Algebra.smul_def]
    exact hc i
  choose a ha using H
  have hc' : algebraMap R K c.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.coe_ne_zero c)
  have he {n : ℕ} {p : MvPolynomial ι R} (hp : p.IsHomogeneous n) :
      p ∈ P.toIdeal ↔ p ∈ (genericRelations a).toIdeal := by
    have hm : algebraMap R K (eval a p) =
        (algebraMap R K c.val) ^ n * p.eval₂ (algebraMap R K) u := by
      rw [map_eval, ← eval₂_eq_eval_map, show algebraMap R K ∘ a =
        (fun i => algebraMap R K c.val * u i) from funext ha, homogeneous_eval_scale _ _ _ hp]
    have hz : eval a p = 0 ↔ p.eval₂ (algebraMap R K) u = 0 := by
      rw [← (map_eq_zero_iff _ (IsFractionRing.injective R K)), hm,
        mul_eq_zero, or_iff_right (pow_ne_zero n hc')]
    refine (hP hp).trans (hz.symm.trans ?_)
    exact ⟨fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n, hp⟩ h,
      fun h => Ideal.toIdeal_homogeneousCore_le _ _ h⟩
  refine ⟨a, SetLike.ext fun p => ?_⟩
  change p ∈ P.toIdeal ↔ p ∈ (genericRelations a).toIdeal
  rw [mem_iff_homogeneousComponent_mem P.isHomogeneous,
    mem_iff_homogeneousComponent_mem (genericRelations a).isHomogeneous]
  exact forall_congr' fun n => he (homogeneousComponent_isHomogeneous n p)

end MMPCheck
