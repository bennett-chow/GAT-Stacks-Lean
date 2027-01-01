/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A nearby actual coordinate translation approximates a product target. -/

noncomputable section
namespace RicciFlow.Geometry
open WithLp
/-- A point near an actual coordinate translation supplies an approximate
preimage of the corresponding product target. The transverse error follows
from squared product comparison and motion estimates, rather than an
assumed inverse for the fiber projection. -/
theorem dist_fiber_product_target_le_of_near_translation
    {M Y : Type*} [PseudoMetricSpace M] [PseudoMetricSpace Y]
    (f : M → ℝ) (x y z : M) (px pz : Y) {s e ρ D L κ E : ℝ}
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (he : 0 ≤ e)
    (hnear : dist z y ≤ ρ) (hxy : dist x y ≤ D) (hxz : dist x z ≤ D)
    (hLip : |f z - f y| ≤ L * dist z y)
    (hcoord : |f y - f x - s| ≤ e)
    (hself : |dist x y ^ 2 - s ^ 2| ≤ κ)
    (hproduct : |dist px pz ^ 2 + (f x - f z) ^ 2 - dist x z ^ 2| ≤ E) :
    dist (toLp 2 (f z, pz)) (toLp 2 (f x + s, px)) ≤
      Real.sqrt ((L * ρ + e) ^ 2 + E + κ + 2 * D * ρ +
        (L * ρ + e) * (|f x - f z| + |s|)) := by
  let c := L * ρ + e
  have hc : 0 ≤ c := by positivity
  have hcoordz : |f z - (f x + s)| ≤ c := by
    have heq : f z - (f x + s) = (f z - f y) + (f y - f x - s) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by
      have hh := hLip.trans (mul_le_mul_of_nonneg_left hnear hL)
      dsimp only [c]
      linarith only [hh, hcoord])
  have hdist : |dist x z ^ 2 - dist x y ^ 2| ≤ 2 * D * ρ := by
    have hd₀ : |dist x z - dist x y| ≤ dist z y := by
      simpa only [dist_comm x] using abs_dist_sub_le z y x
    have hd : |dist x z - dist x y| ≤ ρ := hd₀.trans hnear
    rw [show dist x z ^ 2 - dist x y ^ 2 =
      (dist x z - dist x y) * (dist x z + dist x y) by ring, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    calc
      _ ≤ ρ * (dist x z + dist x y) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ ρ * (2 * D) := mul_le_mul_of_nonneg_left (by linarith only [hxy, hxz]) hρ
      _ = _ := by ring
  have hscalar : |(f x - f z) ^ 2 - s ^ 2| ≤ c * (|f x - f z| + |s|) := by
    have hsum : |(f x - f z) + s| ≤ c := by
      simpa only [show (f x - f z) + s = -(f z - (f x + s)) by ring, abs_neg] using hcoordz
    rw [show (f x - f z) ^ 2 - s ^ 2 =
      ((f x - f z) + s) * ((f x - f z) - s) by ring, abs_mul]
    exact mul_le_mul hsum (abs_sub _ _) (abs_nonneg _) hc
  have hcoordsq : (f z - (f x + s)) ^ 2 ≤ c ^ 2 := by
    have hh := abs_le.mp hcoordz
    nlinarith only [hh.1, hh.2, mul_nonneg
      (show 0 ≤ c - (f z - (f x + s)) by linarith only [hh.2])
      (show 0 ≤ c + (f z - (f x + s)) by linarith only [hh.1])]
  have hpsq : dist px pz ^ 2 ≤ E + κ + 2 * D * ρ + c * (|f x - f z| + |s|) := by
    have hp := (abs_le.mp hproduct).2
    have hd := (abs_le.mp hdist).2
    have hs := (abs_le.mp hself).2
    have hf := (abs_le.mp hscalar).1
    linarith only [hp, hd, hs, hf]
  have hsq : dist (toLp 2 (f z, pz)) (toLp 2 (f x + s, px)) ^ 2 ≤
      c ^ 2 + E + κ + 2 * D * ρ + c * (|f x - f z| + |s|) := by
    rw [prod_dist_sq_eq_of_L2, toLp_fst, toLp_fst, toLp_snd, toLp_snd, Real.dist_eq,
      sq_abs, dist_comm pz px]
    linarith only [hcoordsq, hpsq]
  have hb := (sq_nonneg (dist (toLp 2 (f z, pz)) (toLp 2 (f x + s, px)))).trans hsq
  have hsqrt := Real.sq_sqrt hb
  have hnonneg := Real.sqrt_nonneg (c ^ 2 + E + κ + 2 * D * ρ + c * (|f x - f z| + |s|))
  change _ ≤ Real.sqrt (c ^ 2 + E + κ + 2 * D * ρ + c * (|f x - f z| + |s|))
  nlinarith only [hsq, hsqrt, hnonneg, dist_nonneg (x := toLp 2 (f z, pz))
    (y := toLp 2 (f x + s, px))]
end RicciFlow.Geometry
