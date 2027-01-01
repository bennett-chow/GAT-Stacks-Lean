import IndexTheory.Donaldson.ThetaNonvanishing
import Mathlib.NumberTheory.Modular
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Modular transport of three theta nonvanishing statements

The full modular group permutes the three theta constants, up to nonzero
multipliers. We express this using only the actual one-variable theta function
and its translates, so no convention for classical theta subscripts is hidden.
-/

namespace IndexTheory.Donaldson

open Complex ModularGroup UpperHalfPlane Matrix
open scoped UpperHalfPlane MatrixGroups

/-- Simultaneous nonvanishing at the three theta-coset representatives. -/
def thetaTripleNonvanishing (τ : ℍ) : Prop :=
  jacobiTheta τ ≠ 0 ∧ jacobiTheta (T • τ : ℍ) ≠ 0 ∧
    jacobiTheta (T • (S • τ) : ℍ) ≠ 0

theorem theta_S_S_smul (τ : ℍ) : S • (S • τ) = τ := by
  have h : S * S = -(1 : SL(2, ℤ)) := by decide
  rw [← mul_smul, h, SL_neg_smul, one_smul]

theorem theta_TST_smul (τ : ℍ) :
    T • (S • (T • τ)) = S • (T⁻¹ • (S • τ)) := by
  have h : T * S * T = -(S * T⁻¹ * S) := by decide
  simpa only [mul_smul, SL_neg_smul] using congrArg (fun g : SL(2, ℤ) => g • τ) h

theorem jacobiTheta_T_inv_ne_zero_iff (τ : ℍ) :
    jacobiTheta (T⁻¹ • τ : ℍ) ≠ 0 ↔ jacobiTheta (T • τ : ℍ) ≠ 0 := by
  simpa only [pow_two, mul_smul, smul_inv_smul] using
    (jacobiTheta_T_sq_ne_zero_iff (T⁻¹ • τ)).symm

theorem jacobiTheta_TST_ne_zero_iff (τ : ℍ) :
    jacobiTheta (T • (S • (T • τ)) : ℍ) ≠ 0 ↔
      jacobiTheta (T • (S • τ) : ℍ) ≠ 0 := by
  rw [theta_TST_smul, jacobiTheta_S_ne_zero_iff, jacobiTheta_T_inv_ne_zero_iff]

theorem thetaTripleNonvanishing_S_iff (τ : ℍ) :
    thetaTripleNonvanishing (S • τ) ↔ thetaTripleNonvanishing τ := by
  simp only [thetaTripleNonvanishing, jacobiTheta_S_ne_zero_iff, theta_S_S_smul]
  tauto

theorem thetaTripleNonvanishing_T_iff (τ : ℍ) :
    thetaTripleNonvanishing (T • τ) ↔ thetaTripleNonvanishing τ := by
  have hT : jacobiTheta (T • (T • τ) : ℍ) ≠ 0 ↔ jacobiTheta τ ≠ 0 := by
    simpa only [pow_two, mul_smul] using jacobiTheta_T_sq_ne_zero_iff τ
  simp only [thetaTripleNonvanishing, hT, jacobiTheta_TST_ne_zero_iff]
  tauto

/-- This transport theorem uses no nonvanishing hypothesis or half-shift
identity: it is a consequence of the S and T² laws and SL₂(Z) generation. -/
theorem thetaTripleNonvanishing_smul_iff (g : SL(2, ℤ)) (τ : ℍ) :
    thetaTripleNonvanishing (g • τ) ↔ thetaTripleNonvanishing τ := by
  have hg : g ∈ Subgroup.closure {S, T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hg using Subgroup.closure_induction generalizing τ with
  | one => simp only [one_smul]
  | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact thetaTripleNonvanishing_S_iff τ
      · exact thetaTripleNonvanishing_T_iff τ
  | mul g h _ _ ihg ihh =>
      rw [mul_smul]
      exact (ihg (h • τ)).trans (ihh τ)
  | inv g _ ih =>
      simpa only [smul_inv_smul] using (ih (g⁻¹ • τ)).symm

/-- Height reduction leaves exactly one analytic high-strip obligation, namely
the TS translate. This implication is not itself global nonvanishing. -/
theorem thetaTripleNonvanishing_of_high_strip
    (hTS : ∀ τ : ℍ, 1 / 2 ≤ τ.im → jacobiTheta (T • (S • τ) : ℍ) ≠ 0)
    (τ : ℍ) : thetaTripleNonvanishing τ := by
  obtain ⟨g, hg⟩ := exists_one_half_le_im_smul τ
  apply (thetaTripleNonvanishing_smul_iff g τ).mp
  refine ⟨jacobiTheta_ne_zero_of_half_le_im hg, ?_, hTS _ hg⟩
  apply jacobiTheta_ne_zero_of_half_le_im
  change 1 / 2 ≤ (T • (g • τ)).im
  simpa only [im_T_smul] using hg

end IndexTheory.Donaldson
