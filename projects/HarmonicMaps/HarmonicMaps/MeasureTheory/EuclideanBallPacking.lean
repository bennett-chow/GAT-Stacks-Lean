/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Euclidean volume packing in an actual containing ball

General-radius version of the elementary Haar-measure argument already used
privately in FirstScaleFullRank. Arbitrary index sets and dimension zero remain
allowed. The containing ball and each original test radius are retained.
-/

section

open Set Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace MeasureTheory

/-- Disjoint positive-radius Euclidean balls contained in one actual ball obey
its dimension-power content bound, for an arbitrary index set. -/
theorem tsum_pow_le_of_disjoint_euclidean_balls_subset_ball
    {d : ℕ} (o : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) {I : Type*}
    (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (hdisj : Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))))
    (hsub : ∀ i, ball (x i) (s i) ⊆ ball o R) :
    ∑' i, ENNReal.ofReal (s i) ^ d ≤ ENNReal.ofReal R ^ d := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (ball o R)
  have hsum : ∑' i, μ (ball (x i) (s i)) ≤ μ univ :=
    tsum_measure_le_measure_univ (fun _ => measurableSet_ball.nullMeasurableSet)
      (fun _ _ hij => (hdisj hij).aedisjoint)
  have hμ (i : I) : μ (ball (x i) (s i)) = volume (ball (x i) (s i)) := by
    change volume.restrict (ball o R) (ball (x i) (s i)) = _
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (hsub i)]
  simp_rw [hμ, Measure.addHaar_ball_of_pos volume _ (hs _),
    finrank_euclideanSpace_fin, ENNReal.ofReal_pow (hs _).le] at hsum
  have hμuniv : μ univ = volume (ball o R) := by
    change volume.restrict (ball o R) univ = _
    rw [Measure.restrict_apply_univ]
  rw [ENNReal.tsum_mul_right, hμuniv,
    Measure.addHaar_ball_of_pos volume o hR,
    finrank_euclideanSpace_fin, ENNReal.ofReal_pow hR.le] at hsum
  exact (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    measure_ball_lt_top.ne).mp hsum

/-- A family centered in B1 with original radii below one has full-dimensional
content at most 2^d. Larger disjointness balls are sufficient. -/
theorem tsum_pow_le_two_pow_of_disjoint_inflated_balls
    {d : ℕ} (o : EuclideanSpace ℝ (Fin d)) {I : Type*}
    (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
    (hx : ∀ i, x i ∈ ball o 1) (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i < 1)
    {C : ℝ} (hC : 1 ≤ C)
    (hdisj : Pairwise (fun i j =>
      Disjoint (ball (x i) (C * s i)) (ball (x j) (C * s j)))) :
    ∑' i, ENNReal.ofReal (s i) ^ d ≤ (2 : ℝ≥0∞) ^ d := by
  have hsmall (i : I) : ball (x i) (s i) ⊆ ball (x i) (C * s i) :=
    ball_subset_ball (by nlinarith only [hC, hs i])
  have hsub (i : I) : ball (x i) (s i) ⊆ ball o 2 := by
    intro y hy
    have hyo := dist_triangle y (x i) o
    have hyx : dist y (x i) < s i := hy
    have hxo : dist (x i) o < 1 := hx i
    exact lt_of_le_of_lt hyo (by linarith only [hyx, hxo, hs1 i])
  simpa only [ENNReal.ofReal_ofNat] using
    tsum_pow_le_of_disjoint_euclidean_balls_subset_ball o (by norm_num : (0 : ℝ) < 2)
      x s hs (fun i j hij => (hdisj hij).mono (hsmall i) (hsmall j)) hsub

end MeasureTheory
end

end
