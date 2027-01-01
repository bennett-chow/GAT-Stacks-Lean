/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.L2Product
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Group.AddTorsor

/-! Radial transport in the genuine Euclidean metric product. Equality in the
product triangle inequality forces proportional factor distances. The explicit
translation error controls every minimizing segment, without selecting rays or
requiring a vector structure on the transverse factor. This is the geometric
input to the finite-shell proof of Cheeger--Colding I Proposition 1.35. -/

noncomputable section
namespace WithLp
open scoped ENNReal

/-- Factor distances are proportional along any minimizing L2-product segment. -/
theorem prod_dist_proportional_of_dist_add_eq
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p x z : WithLp 2 (X × Y)) (hseg : dist p x + dist x z = dist p z) :
    dist p z * dist p.fst x.fst = dist p x * dist p.fst z.fst ∧
      dist p z * dist p.snd x.snd = dist p x * dist p.snd z.snd := by
  let u : WithLp 2 (ℝ × ℝ) := toLp 2 (dist p.fst x.fst, dist p.snd x.snd)
  let v : WithLp 2 (ℝ × ℝ) := toLp 2 (dist x.fst z.fst, dist x.snd z.snd)
  have hu : ‖u‖ = dist p x := by
    have hh := prod_norm_sq_eq_of_L2 u
    change ‖u‖ ^ 2 = |dist p.fst x.fst| ^ 2 + |dist p.snd x.snd| ^ 2 at hh
    simp only [sq_abs] at hh
    exact (sq_eq_sq₀ (norm_nonneg u) dist_nonneg).mp
      (hh.trans (prod_dist_sq_eq_of_L2 p x).symm)
  have hv : ‖v‖ = dist x z := by
    have hh := prod_norm_sq_eq_of_L2 v
    change ‖v‖ ^ 2 = |dist x.fst z.fst| ^ 2 + |dist x.snd z.snd| ^ 2 at hh
    simp only [sq_abs] at hh
    exact (sq_eq_sq₀ (norm_nonneg v) dist_nonneg).mp
      (hh.trans (prod_dist_sq_eq_of_L2 x z).symm)
  obtain ⟨hfst, hsnd⟩ := prod_dist_add_eq_of_dist_add_eq p x z hseg
  have huv : ‖u + v‖ = dist p z := by
    have hh := prod_norm_sq_eq_of_L2 (u + v)
    change ‖u + v‖ ^ 2 = |dist p.fst x.fst + dist x.fst z.fst| ^ 2 +
      |dist p.snd x.snd + dist x.snd z.snd| ^ 2 at hh
    rw [hfst, hsnd, sq_abs, sq_abs] at hh
    exact (sq_eq_sq₀ (norm_nonneg (u + v)) dist_nonneg).mp
      (hh.trans (prod_dist_sq_eq_of_L2 p z).symm)
  have heq : ‖u + v‖ = ‖u‖ + ‖v‖ := by rw [huv, hu, hv, hseg]
  have hc := norm_add_eq_iff_real.mp heq
  have hc1 := congrArg (fun w : WithLp 2 (ℝ × ℝ) => w.fst) hc
  have hc2 := congrArg (fun w : WithLp 2 (ℝ × ℝ) => w.snd) hc
  rw [hu, hv] at hc1 hc2
  change dist x z * dist p.fst x.fst = dist p x * dist x.fst z.fst at hc1
  change dist x z * dist p.snd x.snd = dist p x * dist x.snd z.snd at hc2
  constructor
  · rw [← hseg, ← hfst, add_mul, mul_add, hc1]
  · rw [← hseg, ← hsnd, add_mul, mul_add, hc2]

end WithLp

namespace WithLp
private theorem dist_le_coord_sum {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x y : WithLp 2 (X × Y)) : dist x y ≤ dist x.fst y.fst + dist x.snd y.snd := by
  apply (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mp
  rw [prod_dist_sq_eq_of_L2]
  nlinarith [mul_nonneg (dist_nonneg (x := x.fst) (y := y.fst))
    (dist_nonneg (x := x.snd) (y := y.snd))]

/-- Radial transport differs from horizontal translation by an explicit transverse error.
The zero-length case is included. -/
theorem prod_dist_translate_endpoint_le
    {X : Type*} [PseudoMetricSpace X] (p x z : WithLp 2 (ℝ × X))
    (hseg : dist p x + dist x z = dist p z) (horder : z.fst ≤ p.fst) (t : ℝ) :
    dist x (toLp 2 (z.fst + t, z.snd)) ≤ |dist x z - t| +
      2 * dist x z * dist p.snd z.snd / dist p z := by
  let y := toLp 2 (z.fst + t, z.snd)
  have hupper := dist_le_coord_sum x y
  change dist x y ≤ dist x.fst (z.fst + t) + dist x.snd z.snd at hupper
  by_cases hL0 : dist p z = 0
  · have hD : dist x z = 0 := by
      linarith [dist_nonneg (x := p) (y := x), dist_nonneg (x := x) (y := z)]
    have hf : x.fst = z.fst := dist_eq_zero.mp (le_antisymm
      ((dist_fst_le x z).trans_eq hD) dist_nonneg)
    have hs : dist x.snd z.snd = 0 := le_antisymm ((dist_snd_le x z).trans_eq hD) dist_nonneg
    simpa only [y, hf, hs, hD, mul_zero, zero_mul, zero_div, add_zero,
      Real.dist_eq, sub_add_cancel_left, zero_sub, abs_neg] using hupper
  have hL : 0 < dist p z := lt_of_le_of_ne dist_nonneg (Ne.symm hL0)
  have hc := (prod_dist_add_eq_of_dist_add_eq p x z hseg).1
  have hzx : z.fst ≤ x.fst := by
    simp only [Real.dist_eq] at hc
    rw [abs_of_nonneg (sub_nonneg.mpr horder)] at hc
    linarith [le_abs_self (p.fst - x.fst), neg_le_abs (x.fst - z.fst)]
  have hrev : dist z x + dist x p = dist z p := by
    rw [dist_comm z x, dist_comm x p, dist_comm z p]
    linarith
  have hp := prod_dist_proportional_of_dist_add_eq z x p hrev
  have hf : dist p z * dist x.fst z.fst = dist x z * dist p.fst z.fst := by
    simpa only [dist_comm z p, dist_comm z x, dist_comm z.fst x.fst,
      dist_comm z.fst p.fst] using hp.1
  have hs : dist p z * dist x.snd z.snd = dist x z * dist p.snd z.snd := by
    simpa only [dist_comm z p, dist_comm z x, dist_comm z.snd x.snd,
      dist_comm z.snd p.snd] using hp.2
  have hfeq : dist x.fst z.fst = dist x z * dist p.fst z.fst / dist p z :=
    (eq_div_iff hL.ne').mpr (by rw [mul_comm]; exact hf)
  have hseq : dist x.snd z.snd = dist x z * dist p.snd z.snd / dist p z :=
    (eq_div_iff hL.ne').mpr (by rw [mul_comm]; exact hs)
  have hdefect : dist x z - dist x.fst z.fst ≤
      dist x z * dist p.snd z.snd / dist p z := by
    rw [hfeq]
    apply (le_div_iff₀ hL).mpr
    rw [sub_mul, div_mul_cancel₀ _ hL.ne']
    have hh := mul_le_mul_of_nonneg_left (dist_le_coord_sum p z)
      (dist_nonneg (x := x) (y := z))
    nlinarith
  have hfirst : dist x.fst (z.fst + t) ≤ |dist x z - t| +
      (dist x z - dist x.fst z.fst) := by
    rw [Real.dist_eq]
    have heq : x.fst - (z.fst + t) =
        (dist x.fst z.fst - dist x z) + (dist x z - t) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzx)]
      ring
    rw [heq]
    have hh := abs_add_le (dist x.fst z.fst - dist x z) (dist x z - t)
    rw [abs_of_nonpos (sub_nonpos.mpr (dist_fst_le x z))] at hh
    linarith
  change dist x y ≤ _
  rw [hseq] at hupper
  calc
    _ ≤ (|dist x z - t| + dist x z * dist p.snd z.snd / dist p z) +
        dist x z * dist p.snd z.snd / dist p z := by linarith
    _ = _ := by ring
end WithLp

namespace WithLp

/-- A nearly fixed radial decrement confines every shadow point to an explicitly enlarged
translated ball. No smoothness or selected geodesic family is needed. -/
theorem prod_dist_near_center_le_of_radial_decrement
    {X : Type*} [PseudoMetricSpace X] (o : X) (x z : WithLp 2 (ℝ × X))
    {s t r ε : ℝ} (hview : 0 < s + t - r)
    (hz : dist z (toLp 2 (-t, o)) ≤ r)
    (hseg : dist (toLp 2 (s, o)) x + dist x z = dist (toLp 2 (s, o)) z)
    (hdec : |dist x z - 2 * t| ≤ ε) :
    dist x (toLp 2 (t, o)) ≤ r + ε + 2 * (2 * t + ε) * r / (s + t - r) := by
  let p := toLp 2 (s, o)
  have hzfst : |z.fst + t| ≤ r := by
    have hh := (dist_fst_le z (toLp 2 (-t, o))).trans hz
    simpa only [toLp_fst, Real.dist_eq, sub_neg_eq_add] using hh
  have hzupper : z.fst + t ≤ r := (le_abs_self _).trans hzfst
  have horder : z.fst ≤ p.fst := by change z.fst ≤ s; linarith
  have hLbound : s + t - r ≤ dist p z := by
    have hh := dist_fst_le p z
    change |s - z.fst| ≤ dist p z at hh
    change z.fst ≤ s at horder
    rw [abs_of_nonneg (sub_nonneg.mpr horder)] at hh
    linarith
  have hLpos : 0 < dist p z := hview.trans_le hLbound
  have hztrans : dist p.snd z.snd ≤ r := by
    have hh := (dist_snd_le z (toLp 2 (-t, o))).trans hz
    simpa only [p, toLp_snd, dist_comm z.snd o] using hh
  have hD : dist x z ≤ 2 * t + ε := by linarith [(abs_le.mp hdec).2]
  have hT : 0 ≤ 2 * t + ε := dist_nonneg.trans hD
  have hr : 0 ≤ r := dist_nonneg.trans hz
  have hquot : 2 * dist x z * dist p.snd z.snd / dist p z ≤
      2 * (2 * t + ε) * r / (s + t - r) := by
    calc
      _ ≤ (2 * (2 * t + ε) * r) / dist p z := by
        apply div_le_div_of_nonneg_right _ hLpos.le
        have hh := mul_le_mul hD hztrans dist_nonneg hT
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hview hLbound
  have he := prod_dist_translate_endpoint_le p x z hseg horder (2 * t)
  have heq := ((IsometryEquiv.vaddConst (2 * t)).withLpProdCongr 2
    (IsometryEquiv.refl X)).dist_eq z (toLp 2 (-t, o))
  change dist (toLp 2 (z.fst + 2 * t, z.snd)) (toLp 2 (-t + 2 * t, o)) =
    dist z (toLp 2 (-t, o)) at heq
  rw [show -t + 2 * t = t by ring] at heq
  have htri := dist_triangle x (toLp 2 (z.fst + 2 * t, z.snd)) (toLp 2 (t, o))
  rw [heq] at htri
  linarith
end WithLp
