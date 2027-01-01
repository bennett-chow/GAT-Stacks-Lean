/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.PositiveSquareRoot

/-! # The smooth orthogonal factor in real polar decomposition

For an invertible real square matrix `A`, the canonical polar factor
`A * (CFC.sqrt (Aᴴ * A))⁻¹` is orthogonal, multiplies the positive square root
back to `A`, and depends smoothly on `A`. The definition is total, while the
orthogonality and smoothness assertions require invertibility.

Analytic statements use the Euclidean operator norm. No Frobenius-norm or
quantitative Lipschitz estimates are asserted here.
-/

open scoped Matrix.Norms.L2Operator MatrixOrder Topology ContDiff
open Filter

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The canonical orthogonal factor of an invertible real matrix, totalized
using matrix inversion and the continuous functional calculus square root. -/
noncomputable def polarFactor (A : Matrix n n ℝ) : Matrix n n ℝ :=
  A * (CFC.sqrt (Aᴴ * A))⁻¹

private theorem posDef_gram_of_isUnit {A : Matrix n n ℝ} (hA : IsUnit A) :
    (Aᴴ * A).PosDef :=
  PosDef.conjTranspose_mul_self A (mulVec_injective_of_isUnit hA)

/-- The canonical polar factor of an invertible real matrix is orthogonal. -/
theorem polarFactor_mem_orthogonalGroup {A : Matrix n n ℝ} (hA : IsUnit A) :
    polarFactor A ∈ orthogonalGroup n ℝ := by
  have hgram := posDef_gram_of_isUnit hA
  let P := CFC.sqrt (Aᴴ * A)
  have hP : P.PosDef := isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt _ hgram.isStrictlyPositive)
  have hsq : P * P = Aᴴ * A := CFC.sqrt_mul_sqrt_self _ hgram.posSemidef.nonneg
  have hd : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP.isUnit
  apply (mem_orthogonalGroup_iff' n ℝ).mpr
  change (A * P⁻¹)ᵀ * (A * P⁻¹) = 1
  rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_mul,
    conjTranspose_nonsing_inv, hP.isHermitian.eq]
  calc
    P⁻¹ * Aᴴ * (A * P⁻¹) = P⁻¹ * (Aᴴ * A) * P⁻¹ := by simp only [mul_assoc]
    _ = P⁻¹ * (P * P) * P⁻¹ := by rw [hsq]
    _ = 1 := by
      simp only [mul_assoc, mul_nonsing_inv P hd, mul_one, nonsing_inv_mul P hd]

/-- Multiplying the polar factor by the canonical positive square root
recovers the original invertible matrix. -/
theorem polarFactor_mul_sqrt {A : Matrix n n ℝ} (hA : IsUnit A) :
    polarFactor A * CFC.sqrt (Aᴴ * A) = A := by
  have hgram := posDef_gram_of_isUnit hA
  have hu : IsUnit (CFC.sqrt (Aᴴ * A)) :=
    (CFC.isUnit_sqrt_iff _ hgram.posSemidef.nonneg).mpr hgram.isUnit
  exact nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hu)

/-- Polar correction fixes every orthogonal matrix. -/
theorem polarFactor_eq_self {A : Matrix n n ℝ} (hA : A ∈ orthogonalGroup n ℝ) :
    polarFactor A = A := by
  have hgram : Aᴴ * A = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff' n ℝ).mp hA
  simp only [polarFactor, hgram, CFC.sqrt_one, inv_one, mul_one]

/-- Polar correction commutes with left multiplication by an orthogonal matrix. -/
theorem polarFactor_orthogonal_mul (A : Matrix n n ℝ) {L : Matrix n n ℝ}
    (hL : L ∈ orthogonalGroup n ℝ) :
    polarFactor (L * A) = L * polarFactor A := by
  have hLL : Lᴴ * L = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff' n ℝ).mp hL
  have hg : (L * A)ᴴ * (L * A) = Aᴴ * A := by
    rw [conjTranspose_mul]
    simp only [mul_assoc, ← mul_assoc Lᴴ L, hLL, one_mul]
  simp only [polarFactor, hg, mul_assoc]

/-- Polar correction commutes with right multiplication by an orthogonal matrix. -/
theorem polarFactor_mul_orthogonal (A : Matrix n n ℝ) {R : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) :
    polarFactor (A * R) = polarFactor A * R := by
  have hRR : R * Rᴴ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff n ℝ).mp hR
  have hRR' : Rᴴ * R = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff' n ℝ).mp hR
  let P := CFC.sqrt (Aᴴ * A)
  have hP : P.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsq : P * P = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  have hs : CFC.sqrt ((A * R)ᴴ * (A * R)) = Rᴴ * P * R := by
    apply CFC.sqrt_unique _ (hP.conjTranspose_mul_mul_same R).nonneg
    calc
      Rᴴ * P * R * (Rᴴ * P * R) = Rᴴ * (P * P) * R := by
        simp only [mul_assoc, ← mul_assoc R Rᴴ, hRR, one_mul]
      _ = (A * R)ᴴ * (A * R) := by rw [hsq, conjTranspose_mul]; simp only [mul_assoc]
  have hRi : R⁻¹ = Rᴴ := inv_eq_left_inv hRR'
  have hRti : Rᴴ⁻¹ = R := inv_eq_left_inv hRR
  simp only [polarFactor, hs, mul_inv_rev, hRi, hRti]
  change A * R * (Rᴴ * (P⁻¹ * R)) = A * P⁻¹ * R
  simp only [mul_assoc, ← mul_assoc R Rᴴ, hRR, one_mul]

/-- Polar correction is equivariant for both orthogonal actions, including
orientation-reversing matrices. This identity also holds at singular inputs. -/
theorem polarFactor_orthogonal_mul_mul_orthogonal (A : Matrix n n ℝ)
    {L R : Matrix n n ℝ} (hL : L ∈ orthogonalGroup n ℝ)
    (hR : R ∈ orthogonalGroup n ℝ) :
    polarFactor (L * A * R) = L * polarFactor A * R := by
  rw [polarFactor_mul_orthogonal _ hR, polarFactor_orthogonal_mul _ hL]

/-- The orthogonal polar factor is smooth at every invertible real matrix. -/
theorem contDiffAt_polarFactor {A : Matrix n n ℝ} (hA : IsUnit A) :
    ContDiffAt ℝ ∞ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A := by
  have hgram := posDef_gram_of_isUnit hA
  have ht : ContDiff ℝ ∞ (fun B : Matrix n n ℝ => Bᴴ) := by
    convert (transposeLinearEquiv n n ℝ ℝ).toContinuousLinearEquiv.contDiff (n := ∞) using 1
    ext B i j
    simp [conjTranspose_apply]
  have hs := (ht.contDiffAt.mul contDiffAt_id).matrix_sqrt hgram
    (Eventually.of_forall fun B => posSemidef_conjTranspose_mul_self B)
  have hu : IsUnit (CFC.sqrt (Aᴴ * A)) :=
    (CFC.isUnit_sqrt_iff _ hgram.posSemidef.nonneg).mpr hgram.isUnit
  have hi : ContDiffAt ℝ ∞ (fun B : Matrix n n ℝ => B⁻¹) (CFC.sqrt (Aᴴ * A)) := by
    simpa only [nonsing_inv_eq_ringInverse, IsUnit.unit_spec] using
      (contDiffAt_ringInverse ℝ hu.unit (n := ∞))
  exact contDiffAt_id.mul (hi.comp A hs)

/-- The canonical polar factor is smooth on the invertible real matrices. -/
theorem contDiffOn_polarFactor :
    ContDiffOn ℝ ∞ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) {A | IsUnit A} :=
  fun _ hA => (contDiffAt_polarFactor hA).contDiffWithinAt

end Matrix
