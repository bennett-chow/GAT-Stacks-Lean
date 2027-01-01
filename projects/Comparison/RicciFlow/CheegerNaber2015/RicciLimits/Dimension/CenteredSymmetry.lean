/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.UnbasedBall
import RicciFlow.CheegerNaber2015.Stratification.BasedChartScales
import RicciFlow.Geometry.Metric.ClosedBallSimilarity

/-! The two opposite Euclidean poles recover the marked center in positive-rank cone tests. -/
noncomputable section
open Set Metric WithLp
open scoped NNReal
namespace WithLp

/-- Quantitative stability of the center of a ball having two opposite Euclidean poles. -/
theorem dist_center_sq_le_of_poles {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace Y] (q : WithLp 2 (E × Y)) (y₀ : Y) (v : E) (hv : ‖v‖ = 1)
    {R e : ℝ} (hR : 0 ≤ R) (he : 0 ≤ e)
    (hp : dist q (toLp 2 (R • v, y₀)) ≤ R + e)
    (hm : dist q (toLp 2 ((-R) • v, y₀)) ≤ R + e) :
    dist q (toLp 2 (0, y₀)) ^ 2 ≤ 2 * R * e + e ^ 2 := by
  have hplus := prod_dist_sq_eq_of_L2 q (toLp 2 (R • v, y₀))
  have hminus := prod_dist_sq_eq_of_L2 q (toLp 2 ((-R) • v, y₀))
  have hz := prod_dist_sq_eq_of_L2 q (toLp 2 (0, y₀))
  simp only [toLp_fst, toLp_snd, dist_eq_norm q.fst, norm_sub_sq_real, norm_smul, hv, mul_one,
    real_inner_smul_right, Real.norm_eq_abs, abs_neg, abs_of_nonneg hR] at hplus hminus
  simp only [toLp_fst, toLp_snd, dist_zero_right] at hz
  nlinarith only [hplus, hminus, hz, (sq_le_sq₀ dist_nonneg (add_nonneg hR he)).mpr hp,
    (sq_le_sq₀ dist_nonneg (add_nonneg hR he)).mpr hm]

end WithLp
namespace Metric

/-- A sufficiently accurate unmarked symmetry test in positive rank gives an actual based
cone chart with the prescribed relative accuracy. The same closed balls are retained. -/
theorem IsQuantitativelySymmetric.hasBasedConeChart {X : Type*} [MetricSpace X] [ProperSpace X]
    {k : ℕ} {ψ : ℝ} (hψ : 0 < ψ) (hψ₁ : ψ ≤ 1) {R : ℝ≥0} {p : X}
    (h : IsQuantitativelySymmetric (k + 1) (ψ ^ 2 / 100) R p) :
    HasBasedConeChart (k + 1) ψ R p := by
  obtain ⟨Z, mZ, cZ, h⟩ := h
  rw [ghDistClosedBalls_comm] at h
  obtain ⟨F, hd, hn⟩ := exists_closedBall_approximation_of_ghDistClosedBalls_lt h
  let v := EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  let c : SplitCone (k + 1) Z := SplitCone.vertex
  let o : closedBall c R := ⟨c, mem_closedBall_self R.property⟩
  have hR : (0 : ℝ) ≤ R := R.property
  let e : ℝ := 2 * (ψ ^ 2 / 100 * (R : ℝ))
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he₁ : e ≤ R := by
    have HH := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hψ.le hψ₁) hR
    dsimp [e]
    nlinarith only [HH, hR]
  have heψ : 4 * e ≤ ψ * R := by
    have HH := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hψ.le hψ₁) hR
    dsimp [e]
    nlinarith only [HH, mul_nonneg hψ.le hR]
  obtain ⟨a, ha⟩ := hn ⟨p, mem_closedBall_self R.property⟩
  change dist (F a).val p ≤ e at ha
  have hpole (t : ℝ) (ht : |t| = R) :
      dist a.val (toLp 2 (t • v, (EuclideanCone.vertex : EuclideanCone Z))) ≤ R + 2 * e := by
    let b : closedBall c R := ⟨_, by
      change dist (toLp 2 (t • v, (EuclideanCone.vertex : EuclideanCone Z)))
        (toLp 2 (0, EuclideanCone.vertex)) ≤ R
      simp [dist_toLp_same_transverse, norm_smul, hv, ht]⟩
    have h₁ := (abs_le.mp (hd a b)).1
    change -e ≤ dist (F a).val (F b).val - dist a.val b.val at h₁
    have h₂ : dist (F b).val p ≤ R := (F b).property
    change dist a.val b.val ≤ R + 2 * e
    linarith only [h₁, h₂, ha, dist_triangle_right (F a).val (F b).val p]
  have hsq := dist_center_sq_le_of_poles a.val EuclideanCone.vertex v hv hR
    (show 0 ≤ 2 * e by positivity) (hpole R (abs_of_nonneg hR))
      (hpole (-R) (by rw [abs_neg, abs_of_nonneg hR]))
  change dist a.val c ^ 2 ≤ _ at hsq
  have hac : dist a.val c ≤ ψ * R / 2 := by
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    have hE := mul_le_mul_of_nonneg_left he₁ he
    calc
      _ ≤ 2 * (R : ℝ) * (2 * e) + (2 * e) ^ 2 := hsq
      _ ≤ 8 * R * e := by nlinarith only [hE]
      _ ≤ _ := by dsimp [e]; nlinarith only [sq_nonneg (ψ * (R : ℝ))]
  have heψ' : e ≤ ψ * R := by linarith only [he, heψ]
  refine ⟨Z, mZ, cZ, F, ⟨?_, fun a b => (hd a b).trans heψ', ?_⟩⟩
  · have H := (abs_le.mp (hd o a)).2
    change dist (F o).val (F a).val - dist c a.val ≤ e at H
    rw [dist_comm c a.val] at H
    change dist (F o).val p ≤ ψ * R
    linarith only [H, hac, heψ, ha, dist_triangle (F o).val (F a).val p]
  · intro z
    obtain ⟨b, hb⟩ := hn z
    exact ⟨b, hb.trans heψ'⟩

end Metric
