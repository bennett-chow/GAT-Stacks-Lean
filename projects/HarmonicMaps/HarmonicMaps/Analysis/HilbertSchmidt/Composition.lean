/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.HilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Ring

/-!
# Right composition of Hilbert--Schmidt operators

The operator norm of the right factor controls the Hilbert--Schmidt square
without a dimension factor. Restriction to a plane retains this estimate.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace ContinuousLinearMap

variable {U E F : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem hilbertSchmidtInner_self_eq_sum_norm_coordinateDual
    [FiniteDimensional ℝ F] (L : E →L[ℝ] F) :
    L.hilbertSchmidtInner L =
      ∑ j, ‖(innerSL ℝ (stdOrthonormalBasis ℝ F j)).comp L‖ ^ 2 := by
  classical
  let bE := stdOrthonormalBasis ℝ E
  let bF := stdOrthonormalBasis ℝ F
  change L.hilbertSchmidtInner L = ∑ j, ‖(innerSL ℝ (bF j)).comp L‖ ^ 2
  rw [hilbertSchmidtInner_eq_sum bE]
  calc
    (∑ i, inner ℝ (L (bE i)) (L (bE i))) =
        ∑ i, ∑ j, (inner ℝ (bF j) (L (bE i))) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_self_eq_norm_sq, bF.sum_sq_inner_right]
    _ = ∑ j, ∑ i, (inner ℝ (bF j) (L (bE i))) ^ 2 := Finset.sum_comm
    _ = ∑ j, ‖(innerSL ℝ (bF j)).comp L‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [bE.norm_dual]
      rfl

/-- Right composition costs only the squared operator norm of the right
factor, with no dimension factor. -/
private theorem hilbertSchmidtInner_comp_self_le_of_finiteTarget
    [FiniteDimensional ℝ F] (L : E →L[ℝ] F) (B : U →L[ℝ] E) :
    (L.comp B).hilbertSchmidtInner (L.comp B) ≤
      ‖B‖ ^ 2 * L.hilbertSchmidtInner L := by
  classical
  rw [hilbertSchmidtInner_self_eq_sum_norm_coordinateDual (L.comp B),
    hilbertSchmidtInner_self_eq_sum_norm_coordinateDual L, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let ℓ : E →L[ℝ] ℝ := (innerSL ℝ (stdOrthonormalBasis ℝ F j)).comp L
  change ‖ℓ.comp B‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖ℓ‖ ^ 2
  calc
    ‖ℓ.comp B‖ ^ 2 ≤ (‖ℓ‖ * ‖B‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (ℓ.opNorm_comp_le B) 2
    _ = ‖B‖ ^ 2 * ‖ℓ‖ ^ 2 := by ring

/-- Right composition costs only the squared operator norm of the right
factor. The target need not be finite-dimensional. -/
theorem hilbertSchmidtInner_comp_self_le (L : E →L[ℝ] F) (B : U →L[ℝ] E) :
    (L.comp B).hilbertSchmidtInner (L.comp B) ≤
      ‖B‖ ^ 2 * L.hilbertSchmidtInner L := by
  exact hilbertSchmidtInner_comp_self_le_of_finiteTarget L.rangeRestrict B

omit [FiniteDimensional ℝ U] in
/-- An operator error restricted to a plane has the same dimension-free
Hilbert--Schmidt energy bound after applying a differential. -/
theorem hilbertSchmidtInner_comp_sub_restrict_le
    (L : E →L[ℝ] F) (D A : U →L[ℝ] E) (P : Submodule ℝ U) [FiniteDimensional ℝ P]
    {η : ℝ} (herror : ‖D - A‖ ≤ η) :
    ((L.comp (D - A)).comp P.subtypeL).hilbertSchmidtInner
        ((L.comp (D - A)).comp P.subtypeL) ≤
      η ^ 2 * L.hilbertSchmidtInner L := by
  have hB : ‖(D - A).comp P.subtypeL‖ ≤ η := by
    calc
      ‖(D - A).comp P.subtypeL‖ ≤ ‖D - A‖ * ‖P.subtypeL‖ :=
        (D - A).opNorm_comp_le P.subtypeL
      _ ≤ ‖D - A‖ * 1 :=
        mul_le_mul_of_nonneg_left P.norm_subtypeL_le (norm_nonneg _)
      _ ≤ η := by simpa only [mul_one] using herror
  have h := hilbertSchmidtInner_comp_self_le L ((D - A).comp P.subtypeL)
  have hsq := pow_le_pow_left₀ (norm_nonneg ((D - A).comp P.subtypeL)) hB 2
  simpa only [comp_assoc] using h.trans
    (mul_le_mul_of_nonneg_right hsq (hilbertSchmidtInner_self_nonneg L))

end ContinuousLinearMap
end
