/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product

/-! # Product-ball density from true scalar level lifting and pairwise comparison -/

noncomputable section

open Metric Set WithLp

namespace Metric

/-- A true scalar lift whose travel cost is close to its longitudinal
displacement projects close to its original transverse point, whenever
the product-distance error is small. -/
theorem dist_transverse_le_of_calibrated_product_lift {Y : Type*} [PseudoMetricSpace Y]
    (a : ℝ) (y z : Y) {R η : ℝ} (hη : 0 ≤ η) (ha : |a| ≤ R)
    (h : dist (toLp 2 (a, y)) (toLp 2 ((0 : ℝ), z)) ≤ |a| + 2 * η) :
    dist y z ≤ Real.sqrt (2 * η * (2 * R + 2 * η)) := by
  have hsq := (sq_le_sq₀ dist_nonneg (by positivity)).mpr h
  rw [prod_dist_sq_eq_of_L2] at hsq
  change dist a 0 ^ 2 + dist y z ^ 2 ≤ _ at hsq
  rw [Real.dist_eq, sub_zero, sq_abs] at hsq
  have hh : dist y z ^ 2 ≤ 2 * η * (2 * R + 2 * η) := by
    nlinarith [sq_abs a, mul_le_mul_of_nonneg_right ha hη]
  simpa only [Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt hh


/-- A scalar base-level map with pairwise small product error on the closed
triple ball approximates every buffered target product point using an actual
preimage in the open single ball. No continuity of the chosen projection is needed. -/
theorem exists_mem_ball_near_product_of_scalar_lifting {X : Type*} [PseudoMetricSpace X]
    (o : X) (u : X → ℝ) {T : Set X} (ho : o ∈ T) (hT : ∀ y ∈ T, u y = 0)
    {R η ε : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hηR : η ≤ R)
    (hbudget : Real.sqrt (2 * η * (2 * R + 2 * η)) + η ≤ ε)
    (π : closedBall o (3 * R) → T) (hfix : ∀ x, ∀ hx : x.val ∈ T, π x = ⟨x.val, hx⟩)
    (hdist : ∀ x y, |dist x.val y.val -
      dist (toLp 2 (u x.val, π x)) (toLp 2 (u y.val, π y))| ≤ η)
    (hlift : ∀ y ∈ T, y ∈ ball o R → ∀ a : ℝ, |a| ≤ R →
      ∃ x, u x = a ∧ dist x y ≤ |a| + η)
    (q : WithLp 2 (ℝ × T)) (hq : q ∈ ball (toLp 2 (0, ⟨o, ho⟩)) (R - ε)) :
    ∃ x : ball o R,
      dist (toLp 2 (u x.val, π ⟨x.val, ball_subset_closedBall
        (ball_subset_ball (show R ≤ 3 * R by linarith) x.property)⟩)) q ≤ ε := by
  let b : WithLp 2 (ℝ × T) := toLp 2 (0, ⟨o, ho⟩)
  let E := Real.sqrt (2 * η * (2 * R + 2 * η))
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hε : 0 ≤ ε := (add_nonneg hE hη).trans hbudget
  have hqb : dist q b < R - ε := hq
  have hqr : dist q b < R := by linarith
  have hqv : |q.fst| ≤ R := by
    have h0 := (dist_fst_le q b).trans hqr.le
    simpa only [b, toLp_fst, Real.dist_eq, sub_zero] using h0
  have hqy : dist q.snd.val o < R := (dist_snd_le q b).trans_lt hqr
  obtain ⟨x, hxa, hxy⟩ := hlift q.snd.val q.snd.property hqy q.fst hqv
  have hx3 : x ∈ closedBall o (3 * R) := by
    change dist x o ≤ 3 * R
    linarith [dist_triangle x q.snd.val o]
  let X₀ : closedBall o (3 * R) := ⟨x, hx3⟩
  let Y₀ : closedBall o (3 * R) := ⟨q.snd.val, hqy.le.trans (by linarith)⟩
  let O₀ : closedBall o (3 * R) := ⟨o, mem_closedBall_self (by positivity)⟩
  let F (z : closedBall o (3 * R)) := toLp 2 (u z.val, π z)
  have hFy : F Y₀ = toLp 2 ((0 : ℝ), q.snd) := by
    dsimp only [F]; rw [hfix Y₀ q.snd.property, hT _ q.snd.property]
  have hFo : F O₀ = b := by dsimp only [F]; rw [hfix O₀ ho, hT _ ho]
  have hFx : F X₀ = toLp 2 (q.fst, π X₀) :=
    congrArg (fun t => toLp 2 (t, π X₀)) hxa
  have hdxy := (abs_le.mp (hdist X₀ Y₀)).1
  change -η ≤ dist x q.snd.val - dist (F X₀) (F Y₀) at hdxy
  rw [hFx, hFy] at hdxy
  have hz := dist_transverse_le_of_calibrated_product_lift q.fst (π X₀) q.snd hη hqv (by linarith)
  have hFq : dist (F X₀) q ≤ E := by
    have hsq := prod_dist_sq_eq_of_L2 (F X₀) q
    rw [hFx] at hsq ⊢
    simp only [toLp_fst, toLp_snd, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add] at hsq
    exact ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq).le.trans hz
  have hxR : x ∈ ball o R := by
    have hh := (abs_le.mp (hdist X₀ O₀)).2
    change dist x o - dist (F X₀) (F O₀) ≤ η at hh
    rw [hFo] at hh
    change dist x o < R
    linarith [dist_triangle (F X₀) q b]
  exact ⟨⟨x, hxR⟩, hFq.trans (by linarith)⟩

end Metric
