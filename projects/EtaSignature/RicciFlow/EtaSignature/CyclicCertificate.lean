/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.LensDedekind

/-!
# Oriented cyclic certificates for a specified representation

A certificate specifies a residue-group equivalence and a positively oriented
orthogonal frame, tied to the actual representation by one generator equation.
Its fields contain no finite defect or eta conclusion. The modulus is proved to
equal the subgroup order. Applications to enumerated carriers use their computed
cardinality as the modulus; real frame data is kept out of executable arithmetic.
-/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect
open scoped Matrix

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {G : Type*} [Group G]

private noncomputable def matrixHom (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)) :
    G →* Matrix (Fin 4) (Fin 4) ℝ where
  toFun g := standardMatrix (ρ g).toLinearEquiv.toLinearMap
  map_one' := by
    rw [map_one]
    change standardMatrix (1 : E4 →ₗ[ℝ] E4) = 1
    simp [standardMatrix]
  map_mul' g h := by
    rw [map_mul]
    change standardMatrix ((ρ g).toLinearEquiv.toLinearMap *
      (ρ h).toLinearEquiv.toLinearMap) = _
    exact LinearMap.toMatrix_mul _ _ _

/-- An oriented normal-form certificate for the restriction of `ρ` to `H`.
The equivalence determines its generator and certifies its order. -/
structure CyclicRestrictionCertificate
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)) (H : Subgroup G)
    (d : ℕ) [NeZero d] (q : (ZMod d)ˣ) where
  equiv : Multiplicative (ZMod d) ≃* H
  frame : Matrix (Fin 4) (Fin 4) ℝ
  orthogonal : frameᵀ * frame = 1
  positive : frame.det = 1
  generator_eq :
    standardMatrix (ρ (equiv (Multiplicative.ofAdd 1))).toLinearEquiv.toLinearMap =
      frame * standardMatrix (lensAction d q (Multiplicative.ofAdd 1)).toLinearEquiv.toLinearMap *
        frameᵀ

/-- The unnormalized intrinsic defect of the restriction to an actual subgroup. -/
noncomputable def subgroupDefectSum (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (H : Subgroup G) [Fintype H] : ℝ := by
  classical
  exact ∑ h ∈ Finset.univ.erase (1 : H),
    rotationCotProduct (standardMatrix (ρ h).toLinearEquiv.toLinearMap)

namespace CyclicRestrictionCertificate

variable {ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)} {H : Subgroup G}
  {d : ℕ} [NeZero d] {q : (ZMod d)ˣ}

theorem card_eq (c : CyclicRestrictionCertificate ρ H d q) : Nat.card H = d := by
  rw [← Nat.card_congr c.equiv.toEquiv, Nat.card_eq_fintype_card]
  simp

/-- The single generator equation determines every element's actual action matrix. -/
theorem matrix_eq (c : CyclicRestrictionCertificate ρ H d q)
    (k : Multiplicative (ZMod d)) :
    standardMatrix (ρ (c.equiv k)).toLinearEquiv.toLinearMap =
      c.frame * standardMatrix (lensAction d q k).toLinearEquiv.toLinearMap * c.frameᵀ := by
  have hk : k = (Multiplicative.ofAdd (1 : ZMod d)) ^ k.toAdd.val := by
    rw [← ofAdd_nsmul]
    simp
  let f := (matrixHom ρ).comp (H.subtype.comp c.equiv.toMonoidHom)
  let l := matrixHom (lensAction d q)
  change f k = c.frame * l k * c.frameᵀ
  rw [hk, map_pow, map_pow]
  have hgen : f (Multiplicative.ofAdd 1) = c.frame * l (Multiplicative.ofAdd 1) * c.frameᵀ :=
    c.generator_eq
  rw [hgen]
  induction k.toAdd.val with
  | zero => simp [mul_eq_one_comm.mp c.orthogonal]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc c.frameᵀ c.frame, c.orthogonal,
      Matrix.one_mul]

/-- Positive conjugacy transfers the intrinsic matrix invariant, without global freeness inputs. -/
theorem rotationCotProduct_eq (c : CyclicRestrictionCertificate ρ H d q)
    (k : Multiplicative (ZMod d)) :
    rotationCotProduct (standardMatrix (ρ (c.equiv k)).toLinearEquiv.toLinearMap) =
      rotationCotProduct (standardMatrix (lensAction d q k).toLinearEquiv.toLinearMap) := by
  rw [c.matrix_eq, rotationCotProduct_conj _ _ c.orthogonal c.positive]

/-- A verified oriented cyclic certificate implies the rational finite defect formula. -/
theorem defect_sum_eq [Fintype H] (c : CyclicRestrictionCertificate ρ H d q) :
    subgroupDefectSum ρ H = 4 * d *
      (DedekindSum.dedekindSumRat (q.val.val : ℤ) d : ℝ) := by
  classical
  have hsum : subgroupDefectSum ρ H =
      ∑ k ∈ Finset.univ.erase (1 : Multiplicative (ZMod d)),
        rotationCotProduct (standardMatrix (lensAction d q k).toLinearEquiv.toLinearMap) := by
    unfold subgroupDefectSum
    apply Finset.sum_bij (fun h _ => c.equiv.symm h)
    · intro h hh
      simpa using hh
    · intro h _ k _ hk
      exact c.equiv.symm.injective hk
    · intro k hk
      refine ⟨c.equiv k, ?_, c.equiv.symm_apply_apply k⟩
      simpa using hk
    · intro h _
      simpa using c.rotationCotProduct_eq (c.equiv.symm h)
  have hq : IsUnit ((q.val.val : ℤ) : ZMod d) := by
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact q.isUnit
  have hl := (cotangentDefect_lensAction d q q.isUnit).trans
    (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
      lensCotangentSum_eq_dedekindSum (q.val.val : ℤ) d hq)
  unfold cotangentDefect at hl
  simp only [Fintype.card_multiplicative, ZMod.card] at hl
  rw [← hsum] at hl
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp at hl
  nlinarith only [hl]

end CyclicRestrictionCertificate

end RicciFlow.EtaSignature
