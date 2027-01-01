/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Segments and direction estimates in Euclidean metric products

The product is Mathlib's `WithLp 2`, with its Euclidean product distance. No
vector-space, smoothness or regularity assumption is made on either factor in
the metric statements. In particular, the transverse factor can be a singular
Ricci-limit space. These are product-space ingredients for CN15 Claim 6;
convergence from approximating manifolds remains a separate obligation.
-/

open scoped ENNReal
namespace WithLp

/-- A canonical finite Lp product of proper factors is proper. -/
instance instProperSpaceProd (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [ProperSpace X] [ProperSpace Y] :
    ProperSpace (WithLp p (X × Y)) :=
  LipschitzWith.properSpace (homeomorphProd p X Y).isProperMap
    (prod_lipschitzWith_ofLp p X Y)

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The squared Euclidean product distance is the sum of the squared factor distances. -/
theorem prod_dist_sq_eq_of_L2 (x y : WithLp 2 (X × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have hdist := prod_dist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x y
  have heq : dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow] using hdist
  rw [heq, Real.sq_sqrt (by positivity)]

private theorem prod_coord_triangle_sq_le (x z y : WithLp 2 (X × Y)) :
    (dist x.fst z.fst + dist z.fst y.fst) ^ 2 +
      (dist x.snd z.snd + dist z.snd y.snd) ^ 2 ≤ (dist x z + dist z y) ^ 2 := by
  let u : WithLp 2 (ℝ × ℝ) := toLp 2 (dist x.fst z.fst, dist x.snd z.snd)
  let v : WithLp 2 (ℝ × ℝ) := toLp 2 (dist z.fst y.fst, dist z.snd y.snd)
  have hu : ‖u‖ = dist x z := by
    have hh := prod_norm_sq_eq_of_L2 u
    change ‖u‖ ^ 2 = |dist x.fst z.fst| ^ 2 + |dist x.snd z.snd| ^ 2 at hh
    simp only [sq_abs] at hh
    exact (sq_eq_sq₀ (norm_nonneg u) dist_nonneg).mp
      (hh.trans (prod_dist_sq_eq_of_L2 x z).symm)
  have hv : ‖v‖ = dist z y := by
    have hh := prod_norm_sq_eq_of_L2 v
    change ‖v‖ ^ 2 = |dist z.fst y.fst| ^ 2 + |dist z.snd y.snd| ^ 2 at hh
    simp only [sq_abs] at hh
    exact (sq_eq_sq₀ (norm_nonneg v) dist_nonneg).mp
      (hh.trans (prod_dist_sq_eq_of_L2 z y).symm)
  have hsum := (sq_le_sq₀ (norm_nonneg (u + v)) (add_nonneg (norm_nonneg u)
    (norm_nonneg v))).mpr (norm_add_le u v)
  rw [prod_norm_sq_eq_of_L2, hu, hv] at hsum
  change |dist x.fst z.fst + dist z.fst y.fst| ^ 2 +
    |dist x.snd z.snd + dist z.snd y.snd| ^ 2 ≤ (dist x z + dist z y) ^ 2 at hsum
  simpa only [sq_abs] using hsum

/-- Small product triangle excess gives small triangle excess in each factor. -/
theorem prod_triangle_excess_le (x z y : WithLp 2 (X × Y)) {ε : ℝ} (hε : 0 ≤ ε)
    (hexcess : dist x z + dist z y ≤ dist x y + ε) :
    dist x.fst z.fst + dist z.fst y.fst - dist x.fst y.fst ≤
        Real.sqrt (ε * (2 * dist x y + ε)) ∧
      dist x.snd z.snd + dist z.snd y.snd - dist x.snd y.snd ≤
        Real.sqrt (ε * (2 * dist x y + ε)) := by
  have hsum := prod_coord_triangle_sq_le x z y
  have hsquare := (sq_le_sq₀ (add_nonneg dist_nonneg dist_nonneg)
    (add_nonneg dist_nonneg hε)).mpr hexcess
  have hx := dist_triangle x.fst z.fst y.fst
  have hy := dist_triangle x.snd z.snd y.snd
  have hxprod := mul_nonneg (dist_nonneg (x := x.fst) (y := y.fst)) (sub_nonneg.mpr hx)
  have hyprod := mul_nonneg (dist_nonneg (x := x.snd) (y := y.snd)) (sub_nonneg.mpr hy)
  have hsq := prod_dist_sq_eq_of_L2 x y
  have hsqrt : Real.sqrt (ε * (2 * dist x y + ε)) ^ 2 = ε * (2 * dist x y + ε) :=
    Real.sq_sqrt (mul_nonneg hε (by positivity))
  have hsqrtnonneg := Real.sqrt_nonneg (ε * (2 * dist x y + ε))
  constructor
  · have hother := sq_nonneg (dist x.snd z.snd + dist z.snd y.snd - dist x.snd y.snd)
    nlinarith
  · have hother := sq_nonneg (dist x.fst z.fst + dist z.fst y.fst - dist x.fst y.fst)
    nlinarith

/-- Equality in the product triangle inequality forces equality in each factor. -/
theorem prod_dist_add_eq_of_dist_add_eq (x z y : WithLp 2 (X × Y))
    (hseg : dist x z + dist z y = dist x y) :
    dist x.fst z.fst + dist z.fst y.fst = dist x.fst y.fst ∧
      dist x.snd z.snd + dist z.snd y.snd = dist x.snd y.snd := by
  have h := prod_triangle_excess_le x z y (le_refl (0 : ℝ)) (by simp [hseg])
  simp only [zero_mul, Real.sqrt_zero] at h
  constructor
  · linarith [dist_triangle x.fst z.fst y.fst, h.1]
  · linarith [dist_triangle x.snd z.snd y.snd, h.2]

/-- The square root of the longitudinal direction defect is controlled by the
transverse distance quotient. -/
theorem prod_sqrt_fst_defect_le (x y : WithLp 2 (X × Y)) (hxy : 0 < dist x y) :
    Real.sqrt (1 - dist x.fst y.fst / dist x y) ≤ dist x.snd y.snd / dist x y := by
  apply (Real.sqrt_le_left (div_nonneg dist_nonneg hxy.le)).mpr
  have hid : 1 - dist x.fst y.fst / dist x y =
      (dist x y ^ 2 - dist x.fst y.fst * dist x y) / dist x y ^ 2 := by
    field_simp
  rw [hid, div_pow]
  apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hxy)).mpr
  have hprod := mul_nonneg (dist_nonneg (x := x.fst) (y := y.fst))
    (sub_nonneg.mpr (dist_fst_le x y))
  nlinarith [prod_dist_sq_eq_of_L2 x y]

/-- Quantitative thin-box confinement for points with small product triangle excess. -/
theorem prod_mem_box_of_triangle_excess {Y : Type*} [PseudoMetricSpace Y]
    (x z y : WithLp 2 (ℝ × Y)) (a b r : ℝ) (q : Y)
    (hx : x.fst ∈ Set.Ioo a b ∧ x.snd ∈ Metric.ball q r)
    (hy : y.fst ∈ Set.Ioo a b ∧ y.snd ∈ Metric.ball q r)
    {ε : ℝ} (hε : 0 ≤ ε) (hexcess : dist x z + dist z y ≤ dist x y + ε) :
    z.fst ∈ Set.Ioo (a - Real.sqrt (ε * (2 * dist x y + ε)) / 2)
        (b + Real.sqrt (ε * (2 * dist x y + ε)) / 2) ∧
      z.snd ∈ Metric.ball q (2 * r + Real.sqrt (ε * (2 * dist x y + ε)) / 2) := by
  obtain ⟨hfirst, hsecond⟩ := prod_triangle_excess_le x z y hε hexcess
  constructor
  · simp only [Real.dist_eq] at hfirst
    rcases le_total x.fst y.fst with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hfirst
      constructor
      · linarith [le_abs_self (x.fst - z.fst), neg_le_abs (z.fst - y.fst), hx.1.1]
      · linarith [neg_le_abs (x.fst - z.fst), le_abs_self (z.fst - y.fst), hy.1.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hfirst
      constructor
      · linarith [le_abs_self (x.fst - z.fst), neg_le_abs (z.fst - y.fst), hy.1.1]
      · linarith [neg_le_abs (x.fst - z.fst), le_abs_self (z.fst - y.fst), hx.1.2]
  · have hxq := hx.2
    have hyq := hy.2
    change dist x.snd q < r at hxq
    change dist y.snd q < r at hyq
    change dist z.snd q < 2 * r + Real.sqrt (ε * (2 * dist x y + ε)) / 2
    have hzx := dist_triangle z.snd x.snd q
    have hzy := dist_triangle z.snd y.snd q
    have hxy := dist_triangle x.snd q y.snd
    rw [dist_comm z.snd x.snd] at hzx
    rw [dist_comm q y.snd] at hxy
    linarith

/-- A minimizing segment in a Euclidean product stays in the longitudinal interval
and in the transverse ball enlarged by a factor of two. -/
theorem prod_mem_box_of_dist_add_eq {Y : Type*} [PseudoMetricSpace Y]
    (x z y : WithLp 2 (ℝ × Y)) (a b r : ℝ) (q : Y)
    (hx : x.fst ∈ Set.Ioo a b ∧ x.snd ∈ Metric.ball q r)
    (hy : y.fst ∈ Set.Ioo a b ∧ y.snd ∈ Metric.ball q r)
    (hseg : dist x z + dist z y = dist x y) :
    z.fst ∈ Set.Ioo a b ∧ z.snd ∈ Metric.ball q (2 * r) := by
  simpa only [zero_mul, Real.sqrt_zero, zero_div, sub_zero, add_zero] using
    prod_mem_box_of_triangle_excess x z y a b r q hx hy (le_refl (0 : ℝ)) (by simp [hseg])

/-- A map with small distance distortion sends a minimizing segment point into
an explicitly enlarged product box. All three points must lie in the distortion domain. -/
theorem prod_mem_box_of_distortion {M Y : Type*} [PseudoMetricSpace M] [PseudoMetricSpace Y]
    (f : M → WithLp 2 (ℝ × Y)) (s : Set M) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ∀ u ∈ s, ∀ v ∈ s, |dist u v - dist (f u) (f v)| ≤ ε)
    (x z y : M) (hxs : x ∈ s) (hzs : z ∈ s) (hys : y ∈ s)
    (hseg : dist x z + dist z y = dist x y) (a b r : ℝ) (q : Y)
    (hx : (f x).fst ∈ Set.Ioo a b ∧ (f x).snd ∈ Metric.ball q r)
    (hy : (f y).fst ∈ Set.Ioo a b ∧ (f y).snd ∈ Metric.ball q r) :
    (f z).fst ∈ Set.Ioo (a - Real.sqrt (3 * ε * (2 * dist (f x) (f y) + 3 * ε)) / 2)
        (b + Real.sqrt (3 * ε * (2 * dist (f x) (f y) + 3 * ε)) / 2) ∧
      (f z).snd ∈ Metric.ball q
        (2 * r + Real.sqrt (3 * ε * (2 * dist (f x) (f y) + 3 * ε)) / 2) := by
  apply prod_mem_box_of_triangle_excess (f x) (f z) (f y) a b r q hx hy
    (by positivity : 0 ≤ 3 * ε)
  have hxz := (abs_le.mp (hdist x hxs z hzs)).1
  have hzy := (abs_le.mp (hdist z hzs y hys)).1
  have hxy := (abs_le.mp (hdist x hxs y hys)).2
  linarith
end WithLp
