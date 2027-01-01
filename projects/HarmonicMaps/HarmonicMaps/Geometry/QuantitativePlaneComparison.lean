/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffineDistance
import HarmonicMaps.Analysis.QuantitativeLinearIndependence

/-!
# Affine plane comparison from quantitatively separated points

Closeness of a base point and separated additional points to an affine subspace
controls distance to that full affine subspace on their affine span. The constant
retains the conditioning loss from successive Gram--Schmidt normalization.

This supplies a valid replacement for the one-sided comparison needed behind
Chow--Jiang--Naber, `Chapter4.tex`,
`rm:affine_plane_defined_general_position_effective`, snapshot `received-2026-10-23`.
It makes no claim about intersections of two affine planes with the same unit ball.
-/
open Set Metric
noncomputable section
namespace AffineSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Errors at separated points control distance to the full comparison affine subspace. -/
theorem infDist_le_of_separated_points (V : AffineSubspace ℝ E) [Nonempty V]
    {k : ℕ} (a : E) (b : Fin k → E) {τ M ε : ℝ} (hτ : 0 < τ)
    (hb : ∀ i, ‖b i - a‖ ≤ M)
    (hsep : ∀ i, τ ≤ infDist (b i - a)
      (Submodule.span ℝ ((fun j => b j - a) '' Set.Iio i) : Set E))
    (hbase : infDist a (V : Set E) ≤ ε) (hpoints : ∀ i, infDist (b i) (V : Set E) ≤ ε)
    {x : E} (hx : x ∈ mk' a (Submodule.span ℝ (Set.range (fun i => b i - a)))) :
    infDist x (V : Set E) ≤
      (1 + 2 * Real.sqrt ((k : ℝ) ^ 2 *
        (1 + 2 / τ ^ 2 * ((k : ℝ) ^ 2 * M ^ 2 + 1)) ^ k) * ‖x - a‖) * ε := by
  let A := V.directionᗮ.starProjection
  let L := Submodule.span ℝ (Set.range (fun i => b i - a))
  let B : ℝ := 1 + 2 / τ ^ 2 * ((k : ℝ) ^ 2 * M ^ 2 + 1)
  let D : ℝ := (k : ℝ) ^ 2 * B ^ k
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hε : 0 ≤ ε := infDist_nonneg.trans hbase
  obtain ⟨⟨q, hq⟩⟩ := (inferInstance : Nonempty V)
  have hnorm (y : E) : infDist y (V : Set E) = ‖A (y - q)‖ :=
    V.infDist_eq_norm_starProjection_orthogonal hq y
  have ha : ‖A (a - q)‖ ≤ ε := by rwa [hnorm] at hbase
  have hi (i : Fin k) : ‖A (b i - a)‖ ≤ 2 * ε := by
    have hbq : ‖A (b i - q)‖ ≤ ε := by simpa only [hnorm] using hpoints i
    have hv : b i - a = (b i - q) - (a - q) := by abel
    rw [hv, map_sub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hHS : (A.comp L.subtypeL).hilbertSchmidtInner (A.comp L.subtypeL) ≤ 4 * D * ε ^ 2 := by
    have hh := A.hilbertSchmidtInner_restrict_span_le_of_separation
      (fun i => b i - a) hτ hb hsep
    have hs : (∑ i, ‖A (b i - a)‖ ^ 2) ≤ (k : ℝ) * (2 * ε) ^ 2 := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
          pow_le_pow_left₀ (norm_nonneg _) (hi i) 2)
    calc
      _ ≤ ((k : ℝ) * B ^ k) * ∑ i, ‖A (b i - a)‖ ^ 2 := hh
      _ ≤ ((k : ℝ) * B ^ k) * ((k : ℝ) * (2 * ε) ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by dsimp only [D]; ring
  have hxL : x - a ∈ L := by simpa only [mem_mk', vsub_eq_sub] using hx
  have hAx : ‖A (x - a)‖ ≤ 2 * Real.sqrt D * ε * ‖x - a‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hh := (A.comp L.subtypeL).norm_apply_sq_le_hilbertSchmidtInner_mul ⟨x - a, hxL⟩
    change ‖A (x - a)‖ ^ 2 ≤
      (A.comp L.subtypeL).hilbertSchmidtInner (A.comp L.subtypeL) * ‖x - a‖ ^ 2 at hh
    apply (hh.trans (mul_le_mul_of_nonneg_right hHS (sq_nonneg _))).trans_eq
    simp only [mul_pow, Real.sq_sqrt hD]
    ring
  rw [hnorm]
  have hv : x - q = (x - a) + (a - q) := by abel
  rw [hv, map_add]
  calc
    _ ≤ ‖A (x - a)‖ + ‖A (a - q)‖ := norm_add_le _ _
    _ ≤ 2 * Real.sqrt D * ε * ‖x - a‖ + ε := add_le_add hAx ha
    _ = _ := by dsimp only [D, B]; ring
end AffineSubspace
