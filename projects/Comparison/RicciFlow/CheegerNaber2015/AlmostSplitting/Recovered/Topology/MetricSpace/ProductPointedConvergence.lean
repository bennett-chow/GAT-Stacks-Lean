/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedCoordinateConvergence
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product
import Mathlib.Tactic

/-! Pointed convergence of actual Euclidean products, with source and target ball buffers. -/
noncomputable section
open Set Metric WithLp Filter
open scoped Topology
namespace Metric

private theorem l2_product_dist_eq_norm
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x y : WithLp 2 (X × Y)) :
    dist x y = ‖(toLp 2 (dist x.fst y.fst, dist x.snd y.snd) : WithLp 2 (ℝ × ℝ))‖ := by
  apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
  rw [prod_dist_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
  change _ = ‖dist x.fst y.fst‖ ^ 2 + ‖dist x.snd y.snd‖ ^ 2
  simp only [Real.norm_eq_abs, sq_abs]

private theorem l2_same_first_norm_difference (a b c : ℝ) :
    |‖(toLp 2 (a, b) : WithLp 2 (ℝ × ℝ))‖ - ‖(toLp 2 (a, c) : WithLp 2 (ℝ × ℝ))‖| ≤
      |b - c| := by
  have hh := abs_norm_sub_norm_le
    (toLp 2 (a, b) : WithLp 2 (ℝ × ℝ)) (toLp 2 (a, c))
  have heq : ‖(toLp 2 (a, b) : WithLp 2 (ℝ × ℝ)) - toLp 2 (a, c)‖ = |b - c| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2]
    change ‖a - a‖ ^ 2 + ‖b - c‖ ^ 2 = |b - c| ^ 2
    rw [sub_self, norm_zero, zero_pow (by decide), zero_add, Real.norm_eq_abs]
  rwa [heq] at hh

private theorem abs_l2_product_dist_difference
    {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (a b : ℝ) (y₁ y₂ : Y) (z₁ z₂ : Z) :
    |dist (toLp 2 (a, y₁)) (toLp 2 (b, y₂)) -
      dist (toLp 2 (a, z₁)) (toLp 2 (b, z₂))| ≤ |dist y₁ y₂ - dist z₁ z₂| := by
  rw [l2_product_dist_eq_norm, l2_product_dist_eq_norm]
  exact l2_same_first_norm_difference (dist a b) (dist y₁ y₂) (dist z₁ z₂)

/-- Taking the canonical Euclidean product with the real line preserves pointed
Gromov--Hausdorff convergence. The bounded-radius maps and their inner-ball
image coverage are constructed from the factor maps. -/
theorem TendstoPointedGromovHausdorff.real_l2_product_coordinates
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [PseudoMetricSpace Y] {p : Y}
    (h : TendstoPointedGromovHausdorff X o p) :
    TendstoPointedGromovHausdorffWithCoordinates (fun n => WithLp 2 (ℝ × X n))
      (fun n => toLp 2 (0, o n)) (toLp 2 ((0 : ℝ), p))
      (fun _ x => x.fst) (fun y => y.fst) := by
  intro R hR ε hε
  let η := min (ε / 4) (R / 8)
  have hη : 0 < η := lt_min (div_pos hε (by norm_num)) (div_pos hR (by norm_num))
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hηR : η ≤ R / 8 := min_le_right _ _
  filter_upwards [h (2 * R) (mul_pos (by norm_num) hR) η hη] with n hn
  obtain ⟨f, hf0, hfd, hden⟩ := hn
  let q : WithLp 2 (ℝ × X n) := toLp 2 (0, o n)
  let q' : WithLp 2 (ℝ × Y) := toLp 2 (0, p)
  let oo : ball (o n) (2 * R) := ⟨o n, by simp only [mem_ball, dist_self]; positivity⟩
  have hf00 : f oo = p := hf0
  have hsnd (x : ball q R) : (x : WithLp 2 (ℝ × X n)).snd ∈ ball (o n) (2 * R) := by
    have hx : dist (x : WithLp 2 (ℝ × X n)) q < R := x.property
    have hh := WithLp.dist_snd_le (x : WithLp 2 (ℝ × X n)) q
    change dist (x : WithLp 2 (ℝ × X n)).snd (o n) < 2 * R
    change dist (x : WithLp 2 (ℝ × X n)).snd (o n) ≤ dist (x : WithLp 2 (ℝ × X n)) q at hh
    linarith
  let F : ball q R → WithLp 2 (ℝ × Y) := fun x =>
    toLp 2 ((x : WithLp 2 (ℝ × X n)).fst, f ⟨(x : WithLp 2 (ℝ × X n)).snd, hsnd x⟩)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · apply (WithLp.ofLp_injective 2)
    change (0, f oo) = (0, p)
    rw [hf00]
  · intro x y
    have hh := abs_l2_product_dist_difference
      (x : WithLp 2 (ℝ × X n)).fst (y : WithLp 2 (ℝ × X n)).fst
      (f ⟨(x : WithLp 2 (ℝ × X n)).snd, hsnd x⟩)
      (f ⟨(y : WithLp 2 (ℝ × X n)).snd, hsnd y⟩)
      (x : WithLp 2 (ℝ × X n)).snd (y : WithLp 2 (ℝ × X n)).snd
    exact hh.trans ((hfd _ _).trans (by linarith))
  · intro y hy
    have hy' : dist y q' < R - ε := hy
    have hysnd : y.snd ∈ ball p (2 * R - η) := by
      have hh := WithLp.dist_snd_le y q'
      change dist y.snd p < 2 * R - η
      change dist y.snd p ≤ dist y q' at hh
      linarith
    obtain ⟨a, ha⟩ := hden y.snd hysnd
    have hda := abs_le.mp (hfd a oo)
    change -η ≤ dist (f a) (f oo) - dist (a : X n) (o n) ∧
      dist (f a) (f oo) - dist (a : X n) (o n) ≤ η at hda
    rw [hf00] at hda
    have ht₁ := dist_triangle (f a) y.snd p
    have ht₂ := dist_triangle y.snd (f a) p
    rw [dist_comm y.snd (f a)] at ht₂
    have hdif : |dist (a : X n) (o n) - dist y.snd p| ≤ 2 * η := by
      rw [abs_le]
      constructor <;> linarith [hda.1, hda.2]
    let x : WithLp 2 (ℝ × X n) := toLp 2 (y.fst, (a : X n))
    have hdiff := abs_l2_product_dist_difference y.fst 0 (a : X n) (o n) y.snd p
    have hxr : x ∈ ball q R := by
      have hh := (abs_le.mp (hdiff.trans hdif)).2
      change dist x q - dist y q' ≤ 2 * η at hh
      change dist x q < R
      linarith
    refine ⟨⟨x, hxr⟩, ?_⟩
    have heq : dist (F ⟨x, hxr⟩) y = dist (f a) y.snd := by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [prod_dist_sq_eq_of_L2]
      change dist y.fst y.fst ^ 2 + dist (f a) y.snd ^ 2 = _
      rw [dist_self, zero_pow (by decide), zero_add]
    rw [heq]
    exact ha.trans (by linarith)
  · intro x
    change dist (x : WithLp 2 (ℝ × X n)).fst (x : WithLp 2 (ℝ × X n)).fst ≤ ε
    simpa only [dist_self] using hε.le

/-- Taking the canonical Euclidean product with the real line preserves pointed
Gromov--Hausdorff convergence. The bounded-radius maps and their inner-ball
image coverage are constructed from the factor maps. -/
theorem TendstoPointedGromovHausdorff.real_l2_product
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [PseudoMetricSpace Y] {p : Y}
    (h : TendstoPointedGromovHausdorff X o p) :
    TendstoPointedGromovHausdorff (fun n => WithLp 2 (ℝ × X n))
      (fun n => toLp 2 (0, o n)) (toLp 2 ((0 : ℝ), p)) :=
  h.real_l2_product_coordinates.to_pointed

end Metric
