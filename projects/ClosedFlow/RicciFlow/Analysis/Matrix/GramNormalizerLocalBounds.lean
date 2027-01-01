/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.GramNormalizerContinuity
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Order.Star.Real

/-! Quantitative local estimates for positive lower Gram normalization. The finite
matrix equation is Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`eq_ONB_y` and its Gram–Schmidt paragraph. The operator norm and linear local
estimate here are the precise finite-matrix repair in the reviewed v3 budget.
A triangular linear projection recovers the perturbation from its symmetric
part. Continuity only selects a neighborhood in which its quadratic remainder
can be absorbed. -/

namespace RicciFlow.Analysis.Matrix

open _root_.Matrix
open scoped Matrix.Norms.L2Operator

private noncomputable def lowerProjection (k : ℕ) :
    Matrix (Fin k) (Fin k) ℝ →L[ℝ] Matrix (Fin k) (Fin k) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M i j => if j < i then M i j else if i = j then M i j / 2 else 0
      map_add' := by
        intro M N
        ext i j
        change (if j < i then M i j + N i j else
          if i = j then (M i j + N i j) / 2 else 0) =
          (if j < i then M i j else if i = j then M i j / 2 else 0) +
          (if j < i then N i j else if i = j then N i j / 2 else 0)
        split_ifs <;> ring
      map_smul' := by
        intro r M
        ext i j
        change (if j < i then r * M i j else
          if i = j then (r * M i j) / 2 else 0) =
          r * (if j < i then M i j else if i = j then M i j / 2 else 0)
        split_ifs <;> ring }

private theorem lowerProjection_symm {k : ℕ} {E : Matrix (Fin k) (Fin k) ℝ}
    (hE : E.IsLowerTriangular) : lowerProjection k (E + E.transpose) = E := by
  classical
  ext i j
  change (if j < i then E i j + E j i else
    if i = j then (E i j + E j i) / 2 else 0) = E i j
  rcases lt_trichotomy i j with h | h | h
  · simp [not_lt.mpr h.le, ne_of_lt h, hE h]
  · subst j
    simp
  · simp [h, hE h]

private theorem matrix_norm_one_le (k : ℕ) : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1 := by
  change ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) 1‖ ≤ 1
  simpa only [map_one, ContinuousLinearMap.one_def] using
    (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin k)))

private theorem matrix_norm_transpose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    ‖A.transpose‖ = ‖A‖ := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using norm_star A

private theorem normalizer_inverse_factor {k : ℕ} {G A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsPositiveLowerGramNormalizer G A) : G = A⁻¹ * (A⁻¹).transpose := by
  classical
  let := invertibleOfRightInverse A (G * A.transpose)
    (by simpa only [Matrix.mul_assoc] using hA.2.2)
  have he := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => A⁻¹ * M * A.transpose⁻¹)
    hA.2.2
  simpa only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
    Matrix.mul_inv_cancel_right_of_invertible, Matrix.mul_inv_of_invertible,
    Matrix.one_mul, Matrix.mul_one, transpose_nonsing_inv] using he

private theorem inverse_norm_sq {k : ℕ} {G A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsPositiveLowerGramNormalizer G A) : ‖A⁻¹‖ * ‖A⁻¹‖ = ‖G‖ := by
  rw [normalizer_inverse_factor hA]
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using (CStarRing.norm_self_mul_star (x := A⁻¹)).symm

private theorem inverse_sub_one {k : ℕ} {G A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsPositiveLowerGramNormalizer G A) : A⁻¹ - 1 = -(A⁻¹ * (A - 1)) := by
  classical
  let := invertibleOfRightInverse A (G * A.transpose)
    (by simpa only [Matrix.mul_assoc] using hA.2.2)
  simp only [Matrix.mul_sub, Matrix.inv_mul_of_invertible, Matrix.mul_one, neg_sub]

private theorem symmetric_error {k : ℕ} {G A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsPositiveLowerGramNormalizer G A) :
    (A - 1) + (A - 1).transpose =
      -(A * (G - 1) * A.transpose) - (A - 1) * (A - 1).transpose := by
  have h : (A - 1) + (A - 1).transpose +
      (A * (G - 1) * A.transpose + (A - 1) * (A - 1).transpose) = 0 := by
    calc
      _ = A * G * A.transpose - 1 := by
        simp only [Matrix.transpose_sub, Matrix.transpose_one]
        noncomm_ring
      _ = 0 := by rw [hA.2.2, sub_self]
  exact (eq_neg_of_add_eq_zero_left h).trans (neg_add _ _)

private theorem boundsAtSize (k : ℕ) : ∃ d L : ℝ,
    0 < d ∧ d ≤ (1 : ℝ) / 2 ∧ 1 ≤ L ∧
    ∀ G A : Matrix (Fin k) (Fin k) ℝ,
      G.PosDef → IsPositiveLowerGramNormalizer G A → ‖G - 1‖ ≤ d →
      ‖A - 1‖ ≤ L * ‖G - 1‖ ∧ ‖A⁻¹ - 1‖ ≤ L * ‖G - 1‖ ∧
      ‖A‖ ≤ 2 ∧ ‖A⁻¹‖ ≤ 2 := by
  classical
  let C : ℝ := max 1 ‖lowerProjection k‖
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hI : IsPositiveLowerGramNormalizer (1 : Matrix (Fin k) (Fin k) ℝ) 1 :=
    ⟨blockTriangular_one, by simp, by simp⟩
  obtain ⟨δ, hδ, hcont⟩ := positiveLowerGramNormalizer_continuity k 1 1
    Matrix.PosDef.one hI (1 / (2 * C)) (by positivity)
  refine ⟨min (1 / 2) (δ / 2), 16 * C, by positivity, min_le_left _ _, by linarith, ?_⟩
  intro G A hG hA hnear
  have hsmall : ‖A - 1‖ < 1 / (2 * C) := by
    apply hcont G A hG hA
    change ‖G - 1‖ < δ
    exact lt_of_le_of_lt (hnear.trans (min_le_right _ _)) (by linarith)
  have hCs : C * ‖A - 1‖ < 1 / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hsmall
    nlinarith
  have hs1 : ‖A - 1‖ ≤ 1 := by
    nlinarith [norm_nonneg (A - 1), mul_nonneg (sub_nonneg.mpr hC) (norm_nonneg (A - 1))]
  have hAnorm : ‖A‖ ≤ 2 := by
    have h := norm_add_le (A - 1) (1 : Matrix (Fin k) (Fin k) ℝ)
    rw [sub_add_cancel] at h
    linarith [matrix_norm_one_le k]
  have hquadratic : ‖(A - 1) * (A - 1).transpose‖ ≤ ‖A - 1‖ * ‖A - 1‖ := by
    simpa only [matrix_norm_transpose] using norm_mul_le (A - 1) (A - 1).transpose
  have hgram : ‖A * (G - 1) * A.transpose‖ ≤ 4 * ‖G - 1‖ := by
    calc
      _ ≤ ‖A‖ * ‖G - 1‖ * ‖A.transpose‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖A‖ * ‖G - 1‖ * ‖A‖ := by rw [matrix_norm_transpose]
      _ ≤ 2 * ‖G - 1‖ * 2 := by gcongr
      _ = 4 * ‖G - 1‖ := by ring
  have hrec : ‖A - 1‖ ≤ C * (4 * ‖G - 1‖ + ‖A - 1‖ * ‖A - 1‖) := by
    calc
      _ = ‖lowerProjection k ((A - 1) + (A - 1).transpose)‖ := by
        rw [lowerProjection_symm (hA.1.sub blockTriangular_one)]
      _ ≤ C * ‖(A - 1) + (A - 1).transpose‖ :=
        ((lowerProjection k).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = C * ‖-(A * (G - 1) * A.transpose) - (A - 1) * (A - 1).transpose‖ := by
        rw [symmetric_error hA]
      _ ≤ C * (‖A * (G - 1) * A.transpose‖ + ‖(A - 1) * (A - 1).transpose‖) := by
        gcongr
        simpa only [norm_neg] using norm_sub_le
          (-(A * (G - 1) * A.transpose)) ((A - 1) * (A - 1).transpose)
      _ ≤ C * (4 * ‖G - 1‖ + ‖A - 1‖ * ‖A - 1‖) := by gcongr
  have hlinear : ‖A - 1‖ ≤ 8 * C * ‖G - 1‖ := by
    have habsorb := mul_le_mul_of_nonneg_right hCs.le (norm_nonneg (A - 1))
    nlinarith
  have hGnorm : ‖G‖ ≤ 3 / 2 := by
    have h := norm_add_le (G - 1) (1 : Matrix (Fin k) (Fin k) ℝ)
    rw [sub_add_cancel] at h
    have hd := hnear.trans (min_le_left _ _)
    linarith [matrix_norm_one_le k]
  have hInvnorm : ‖A⁻¹‖ ≤ 2 := by
    have hs := inverse_norm_sq hA
    nlinarith [norm_nonneg A⁻¹]
  have hInvlinear : ‖A⁻¹ - 1‖ ≤ 16 * C * ‖G - 1‖ := by
    calc
      _ = ‖A⁻¹ * (A - 1)‖ := by rw [inverse_sub_one hA, norm_neg]
      _ ≤ ‖A⁻¹‖ * ‖A - 1‖ := norm_mul_le _ _
      _ ≤ 2 * (8 * C * ‖G - 1‖) := by gcongr
      _ = 16 * C * ‖G - 1‖ := by ring
  refine ⟨?_, hInvlinear, hAnorm, hInvnorm⟩
  exact hlinear.trans (by nlinarith [mul_nonneg hCpos.le (norm_nonneg (G - 1))])

/-- Uniform quantitative local bounds for actual positive lower triangular Gram
normalizers in every size at most `n`, including the empty size. The radius is
closed, the norm is the Euclidean operator norm, and the inverse is the actual
matrix inverse. The constants are chosen before the rank and matrices. -/
theorem exists_positiveLowerGramNormalizer_local_bounds (n : ℕ) : ∃ d L : ℝ,
    0 < d ∧ d ≤ (1 : ℝ) / 2 ∧ 1 ≤ L ∧
    ∀ k : ℕ, k ≤ n → ∀ G A : Matrix (Fin k) (Fin k) ℝ,
      G.PosDef → A.IsLowerTriangular → (∀ i, 0 < A i i) →
      A * G * A.transpose = 1 →
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (G - 1)‖ ≤ d →
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (A - 1)‖ ≤
          L * ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (G - 1)‖ ∧
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (A⁻¹ - 1)‖ ≤
          L * ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (G - 1)‖ ∧
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ ≤ 2 ∧
      ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A⁻¹‖ ≤ 2 := by
  change ∃ d L : ℝ, 0 < d ∧ d ≤ (1 : ℝ) / 2 ∧ 1 ≤ L ∧
    ∀ k : ℕ, k ≤ n → ∀ G A : Matrix (Fin k) (Fin k) ℝ,
      G.PosDef → A.IsLowerTriangular → (∀ i, 0 < A i i) →
      A * G * A.transpose = 1 → ‖G - 1‖ ≤ d →
      ‖A - 1‖ ≤ L * ‖G - 1‖ ∧ ‖A⁻¹ - 1‖ ≤ L * ‖G - 1‖ ∧
      ‖A‖ ≤ 2 ∧ ‖A⁻¹‖ ≤ 2
  induction n with
  | zero =>
    obtain ⟨d, L, hd, hdhalf, hL, hb⟩ := boundsAtSize 0
    refine ⟨d, L, hd, hdhalf, hL, ?_⟩
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    intro G A hG hl hp he hn
    exact hb G A hG ⟨hl, hp, he⟩ hn
  | succ n ih =>
    obtain ⟨d₀, L₀, hd₀, hd₀half, hL₀, hb₀⟩ := ih
    obtain ⟨d₁, L₁, hd₁, hd₁half, hL₁, hb₁⟩ := boundsAtSize (n + 1)
    refine ⟨min d₀ d₁, max L₀ L₁, lt_min hd₀ hd₁,
      (min_le_left _ _).trans hd₀half, hL₀.trans (le_max_left _ _), ?_⟩
    intro k hk G A hG hl hp he hn
    rcases lt_or_eq_of_le hk with hk | hk
    · have hb := hb₀ k (Nat.le_of_lt_succ hk) G A hG hl hp he
        (hn.trans (min_le_left _ _))
      refine ⟨hb.1.trans ?_, hb.2.1.trans ?_, hb.2.2⟩ <;>
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · subst k
      have hb := hb₁ G A hG ⟨hl, hp, he⟩ (hn.trans (min_le_right _ _))
      refine ⟨hb.1.trans ?_, hb.2.1.trans ?_, hb.2.2⟩ <;>
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end RicciFlow.Analysis.Matrix
