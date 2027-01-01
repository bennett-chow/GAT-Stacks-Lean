/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.LowerTriangularGramNormalizer
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

/-! Continuity of positive lower triangular Gram normalization. This is the finite
matrix continuity used after `eq_ONB_y` in the proof of Bamler's Transformation
Theorem (`Prop_Transformation_Theorem`, arXiv:2009.03243v2). The proof uses compactness
and the identity `G⁻¹ = A.transpose * A`, rather than a quantitative estimate. -/

namespace RicciFlow.Analysis.Matrix

open _root_.Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

private theorem normalizer_inverse {k : ℕ} {G A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsPositiveLowerGramNormalizer G A) : G⁻¹ = A.transpose * A := by
  classical
  let := invertibleOfRightInverse A (G * A.transpose)
    (by simpa only [Matrix.mul_assoc] using hA.2.2)
  apply Matrix.inv_eq_right_inv
  have h : A * (G * A.transpose) = 1 := by
    simpa only [Matrix.mul_assoc] using hA.2.2
  calc
    G * (A.transpose * A) = (A⁻¹ * (A * (G * A.transpose))) * A := by
      simp only [Matrix.inv_mul_cancel_left_of_invertible, Matrix.mul_assoc]
    _ = 1 := by rw [h]; simp only [Matrix.mul_one, Matrix.inv_mul_of_invertible]

private theorem normalizer_limit {k : ℕ}
    {G A : ℕ → Matrix (Fin k) (Fin k) ℝ} {G₀ C : Matrix (Fin k) (Fin k) ℝ}
    (hG : Tendsto G atTop (𝓝 G₀)) (hC : Tendsto A atTop (𝓝 C))
    (hA : ∀ n, IsPositiveLowerGramNormalizer (G n) (A n)) :
    IsPositiveLowerGramNormalizer G₀ C := by
  classical
  have he (i j : Fin k) : Tendsto (fun n => A n i j) atTop (𝓝 (C i j)) :=
    ((continuous_id.matrix_elem i j).tendsto C).comp hC
  have hl : C.IsLowerTriangular := by
    intro i j hij
    exact tendsto_nhds_unique (he i j)
      (by simpa only [(hA _).1 hij] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have hn (i : Fin k) : 0 ≤ C i i :=
    ge_of_tendsto' (he i i) fun n => ((hA n).2.1 i).le
  have hnorm : C * G₀ * C.transpose = 1 := by
    have ht : Tendsto (fun n => (A n).transpose) atTop (𝓝 C.transpose) :=
      (continuous_id.matrix_transpose.tendsto C).comp hC
    exact tendsto_nhds_unique ((hC.mul hG).mul ht)
      (by simpa only [(hA _).2.2] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Matrix (Fin k) (Fin k) ℝ))
          atTop (𝓝 1)))
  -- The limiting equation forces invertibility. A triangular determinant then
  -- excludes zero diagonal entries, upgrading their nonnegative limits.
  have hd : C.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse
    (by simpa only [Matrix.mul_assoc] using hnorm)
  rw [Matrix.det_of_isLowerTriangular C hl] at hd
  refine ⟨hl, fun i => lt_of_le_of_ne (hn i) ?_, hnorm⟩
  exact Ne.symm ((Finset.prod_ne_zero_iff.mp hd) i (Finset.mem_univ i))

private theorem normalizer_norm_sq {k : ℕ} {G A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsPositiveLowerGramNormalizer G A) : ‖A‖ * ‖A‖ = ‖G⁻¹‖ := by
  simpa only [Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← normalizer_inverse hA] using
    (CStarRing.norm_star_mul_self (x := A)).symm

/-- The positive lower triangular Gram normalizer depends continuously on its
positive definite Gram matrix, in the Euclidean operator norm, in every finite
size including zero. This is a continuity statement for the normalization graph. -/
theorem positiveLowerGramNormalizer_continuity
    (k : ℕ) (G₀ A₀ : Matrix (Fin k) (Fin k) ℝ)
    (hG₀ : G₀.PosDef) (hA₀ : IsPositiveLowerGramNormalizer G₀ A₀)
    (e : ℝ) (he : 0 < e) : ∃ d : ℝ, 0 < d ∧
      ∀ G A : Matrix (Fin k) (Fin k) ℝ,
        G.PosDef → IsPositiveLowerGramNormalizer G A →
        ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (G - G₀)‖ < d →
        ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (A - A₀)‖ < e := by
  classical
  change ∃ d : ℝ, 0 < d ∧ ∀ G A : Matrix (Fin k) (Fin k) ℝ,
    G.PosDef → IsPositiveLowerGramNormalizer G A → ‖G - G₀‖ < d → ‖A - A₀‖ < e
  by_contra h
  push Not at h
  have hseq (n : ℕ) := h ((↑n + 1)⁻¹) (by positivity : (0 : ℝ) < (↑n + 1)⁻¹)
  choose G A hG hA hdist hfar using hseq
  -- Failure of the epsilon-delta statement gives a converging Gram sequence
  -- whose normalizers stay a fixed positive distance from the base normalizer.
  have htG : Tendsto G atTop (𝓝 G₀) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hdist n).le)
      (by simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1 / (↑n + 1 : ℝ)) atTop (𝓝 0)))
  have hu : IsUnit G₀.det := (Matrix.isUnit_iff_isUnit_det G₀).mp hG₀.isUnit
  have hi : ContinuousAt (fun B : Matrix (Fin k) (Fin k) ℝ => B⁻¹) G₀ :=
    continuousAt_matrix_inv G₀ (by
      simpa only [hu.unit_spec] using NormedRing.inverse_continuousAt hu.unit)
  have htI : Tendsto (fun n => (G n)⁻¹) atTop (𝓝 G₀⁻¹) := hi.tendsto.comp htG
  have hb : ∀ᶠ n in atTop, ‖(G n)⁻¹‖ < ‖G₀⁻¹‖ + 1 :=
    (tendsto_order.mp htI.norm).2 _ (by linarith)
  -- Inverse continuity and the CStar identity bound the normalizers in a
  -- compact ball. No quantitative local normalization estimate is used.
  have hball : ∀ᶠ n in atTop, A n ∈ Metric.closedBall 0 (‖G₀⁻¹‖ + 2) := by
    filter_upwards [hb] with n hn
    rw [Metric.mem_closedBall, dist_zero_right]
    have hs := normalizer_norm_sq (hA n)
    have ha := norm_nonneg (A n)
    have hg := norm_nonneg G₀⁻¹
    nlinarith [sq_nonneg (‖A n‖ - 1), sq_nonneg (‖G₀⁻¹‖ + 1)]
  obtain ⟨C, _, φ, hφ, htC⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin k) (Fin k) ℝ) (‖G₀⁻¹‖ + 2)).tendsto_subseq'
      hball.frequently
  -- Closedness of the normalization graph and uniqueness identify the limit.
  have hC : IsPositiveLowerGramNormalizer G₀ C :=
    normalizer_limit (htG.comp hφ.tendsto_atTop) htC (fun n => hA (φ n))
  have hCA : C = A₀ := (existsUnique_positiveLowerGramNormalizer G₀ hG₀).unique hC hA₀
  have ht0 : Tendsto (fun n => ‖A (φ n) - A₀‖) atTop (𝓝 0) := by
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hCA ▸ htC)
  have hle : e ≤ 0 := ge_of_tendsto' ht0 (fun n => hfar (φ n))
  exact (not_le_of_gt he) hle

end RicciFlow.Analysis.Matrix
