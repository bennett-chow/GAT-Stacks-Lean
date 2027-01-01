/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Restriction
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingNormalizationClose
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingMatrixStability

/-!
# A single normalization on nested splitting balls

A fixed reference map is already a splitting on a smaller ball. If a positive
triangular change of its coordinates splits the larger ball, then the same
reference map splits there up to a controlled factor in the tolerance. This
makes the normalization in the passage from (5.6) to (5.7) independent of
the observation radius.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator

namespace Matrix

/-- The inverse of a lower triangular matrix with strictly positive diagonal
has strictly positive diagonal. -/
theorem IsLowerTriangular.pos_inv_apply_diag {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hAp : ∀ i, 0 < A i i) (a : Fin k) : 0 < A⁻¹ a a := by
  have hd : 0 < A.det := by
    rw [det_of_isLowerTriangular A hAt]
    exact Finset.prod_pos fun i _ => hAp i
  let : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hd.ne')
  have ht : A⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hAt
  have he : A a a * A⁻¹ a a = 1 := by
    rw [← Matrix.one_apply_eq a (α := ℝ), ← Matrix.mul_inv_of_invertible A, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_single a
    · intro b _ hba
      rcases lt_or_gt_of_ne hba with h | h
      · rw [ht h, mul_zero]
      · rw [hAt h, zero_mul]
    · simp
  nlinarith [hAp a]

end Matrix

namespace DifferentialGeometry

open Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

universe u

/-- A fixed positive triangular normalization propagates from a smaller
splitting ball to a larger one, with a linear loss depending only on the
rank and relative ball volume. -/
theorem exists_reference_splitting_enlargement_constants (k : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C > 0, ∃ η > 0, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
      {g : SmoothRiemannianMetric I M} {u : Fin k → M → ℝ} {o : M} {s R ε : ℝ},
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      s ≤ R → IsComponentSplittingOnBall g u o s ε →
      (riemannianVolumeMeasure I M g) (riemannianBallOf g o R) ≤
        ENNReal.ofReal D * (riemannianVolumeMeasure I M g) (riemannianBallOf g o s) →
      ε ≤ η → ∀ {A : Matrix (Fin k) (Fin k) ℝ}, A.IsLowerTriangular → (∀ i, 0 < A i i) →
      IsComponentSplittingOnBall g (fun a y => ∑ b, A a b * u b y) o R ε →
      IsComponentSplittingOnBall g u o R (C * ε) := by
  let K := 8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)
  let J := (D + 2) * (K + 1) * ((k : ℝ) + 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hD2 : 1 ≤ D + 2 := by linarith
  have hK1 : 1 ≤ K + 1 := by linarith
  have hk1 : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hf : D + 2 ≤ (D + 2) * (K + 1) := le_mul_of_one_le_right (by linarith) hK1
  have h1J : 1 ≤ J :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD2 hK1) hk1
  have hkj : (D + 2) * (k : ℝ) ≤ J := mul_le_mul hf (by linarith) (Nat.cast_nonneg _)
    (by positivity)
  have hKj : K * (D + 2) ≤ J := by
    rw [mul_comm]
    apply (mul_le_mul_of_nonneg_left (show K ≤ K + 1 by linarith) (by linarith : 0 ≤ D + 2)).trans
    exact le_mul_of_one_le_right (by positivity) hk1
  refine ⟨32 * ((k : ℝ) + 1) * J, by positivity, (2 * J)⁻¹, by positivity, ?_⟩
  intro M _ _ _ _ _ g u o s R ε
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hsR hs hvol hε A hAt hAp hR
  let w := fun a y => ∑ b, A a b * u b y
  have hε0 := hs.tolerance_pos
  have hjε : J * ε ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * J)).mp
      (show ε ≤ 1 / (2 * J) by simpa only [one_div] using hε)
    linarith
  let θ := (D + 2) * ε
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hεθ : ε ≤ θ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hD2 hε0.le
  have hDsq : D * ε ^ 2 < θ ^ 2 := by
    have hcoef : D < (D + 2) ^ 2 := by nlinarith [sq_nonneg D]
    simpa only [θ, mul_pow] using mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos hε0)
  have hws : IsComponentSplittingOnBall g w o s θ :=
    hR.of_subset_of_mass_le hs.radius_pos hsR hθ hεθ hD hDsq (riemannianBallOf_mono _ _ hsR)
      hs.mass_ne_zero hs.mass_ne_top hvol
  have hdet : 0 < A.det := by
    rw [Matrix.det_of_isLowerTriangular A hAt]
    exact Finset.prod_pos fun a _ => hAp a
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet.ne')
  have hrecover : (fun a y => ∑ b, A⁻¹ a b * w b y) = u := by
    funext a y
    change (A⁻¹ *ᵥ (A *ᵥ fun b => u b y)) a = _
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  have hsmall : (k : ℝ) * θ ≤ 1 / 2 := by
    calc
      (k : ℝ) * θ = ((D + 2) * k) * ε := by dsimp [θ]; ring
      _ ≤ J * ε := mul_le_mul_of_nonneg_right hkj hε0.le
      _ ≤ 1 / 2 := hjε
  have hclose : ‖A⁻¹ - 1‖ ≤ K * θ :=
    hws.norm_normalization_sub_one_le hsmall (Matrix.blockTriangular_inv_of_blockTriangular hAt)
      (hAt.pos_inv_apply_diag hAp) (hrecover.symm ▸ hs.mono hεθ)
  have hεJ : ε ≤ J * ε := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1J hε0.le
  have hnJ : ‖A⁻¹ - 1‖ ≤ J * ε := hclose.trans (by
    dsimp only [θ]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKj hε0.le)
  have hwR : IsComponentSplittingOnBall g w o R (J * ε) := hR.mono hεJ
  have hm := hwR.matrix_of_norm_sub_one_le (by linarith) A⁻¹ hnJ
  rw [← mul_assoc, hrecover] at hm
  exact hm

end DifferentialGeometry
