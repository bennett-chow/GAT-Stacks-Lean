/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.Geometry.Metric.CoordinateMotionChain
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product

/-! Actual full-coordinate correction, squared product control, and product coverage. -/

noncomputable section

namespace RicciFlow.Geometry
open Set WithLp
private theorem sum_coordinate_single {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin k, v i • PiLp.single 2 i (1 : ℝ) = v := by
  ext i
  change (ofLp (∑ j : Fin k,
    v j • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin k)))) i = v i
  rw [ofLp_sum]
  simp [Pi.single_apply, mul_ite]
private theorem coordinate_index_eq {k : ℕ} [NeZero k] (i : Fin k) :
    Fin.ofNat k i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt
private theorem sum_range_coordinate_single {k : ℕ} [NeZero k]
    (v : EuclideanSpace ℝ (Fin k)) :
    (∑ i ∈ Finset.range k, v (Fin.ofNat k i) • PiLp.single 2 (Fin.ofNat k i) 1) = v := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [coordinate_index_eq]
  exact sum_coordinate_single v

/-- Correct every coordinate toward one fixed tuple using the actual
returned point maps, in their fixed index order. -/
def coordinateCorrection {M : Type*} {G : Set M} {k : ℕ} [NeZero k]
    (P : Fin k → ℝ → G → G) (u : M → EuclideanSpace ℝ (Fin k))
    (c : EuclideanSpace ℝ (Fin k)) (x : G) : G :=
  coordinateMotionChain P (Fin.ofNat k)
    (fun i => c (Fin.ofNat k i) - u x.val (Fin.ofNat k i)) x k

/-- The actual successive coordinate correction reaches the target tuple
up to accumulated coordinate error and stays in the controlled inner ball. -/
theorem coordinateCorrection_control
    {M : Type*} [MetricSpace M] {G : Set M} {k : ℕ} [NeZero k]
    (P : Fin k → ℝ → G → G) (u : M → EuclideanSpace ℝ (Fin k))
    (o : M) (c : EuclideanSpace ℝ (Fin k))
    {R T L d ε : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hmove : ∀ j t (x : G), x.val ∈ Metric.ball o R → |t| ≤ T →
      dist x.val (P j t x).val ≤ L * |t| + d)
    (hcoord : ∀ j t (x : G), x.val ∈ Metric.ball o R → |t| ≤ T →
      ‖u (P j t x).val - u x.val - t • PiLp.single 2 j 1‖ ≤ ε)
    (x : G) (ht : ∀ i, |c i - u x.val i| ≤ T)
    (hbudget : dist o x.val + ∑ i : Fin k, (L * |c i - u x.val i| + d) < R) :
    (coordinateCorrection P u c x).val ∈ Metric.ball o R ∧
    dist x.val (coordinateCorrection P u c x).val ≤
      ∑ i : Fin k, (L * |c i - u x.val i| + d) ∧
    ‖u (coordinateCorrection P u c x).val - c‖ ≤ (k : ℝ) * ε := by
  let j := Fin.ofNat k
  let t := fun i => c (j i) - u x.val (j i)
  have hsum : (∑ i ∈ Finset.range k, (L * |t i| + d)) =
      ∑ i : Fin k, (L * |c i - u x.val i| + d) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [t, j, coordinate_index_eq]
  have hb : dist o x.val + ∑ i ∈ Finset.range k, (L * |t i| + d) < R := hsum ▸ hbudget
  obtain ⟨hinner, hdist, htuple⟩ := coordinateMotionChain_control P u o hL hd hmove hcoord
    k j t x (fun i _ => ht (j i)) hb
  refine ⟨hinner k le_rfl, hdist.trans_eq hsum, ?_⟩
  have hv : (∑ i ∈ Finset.range k, t i • PiLp.single 2 (j i) 1) = c - u x.val :=
    sum_range_coordinate_single (c - u x.val)
  rw [hv] at htuple
  change ‖u (coordinateMotionChain P j t x k).val - c‖ ≤ _
  simpa only [sub_sub_sub_cancel_right] using htuple

/-- Two actual corrections toward the same target tuple give the squared
metric product estimate, without assuming a projection or a lower bound. -/
theorem coordinateCorrection_quadratic_product_control
    {M : Type*} [MetricSpace M] {G : Set M} {k : ℕ} [NeZero k]
    (P : Fin k → ℝ → G → G) (u : M → EuclideanSpace ℝ (Fin k))
    (o : M) (c : EuclideanSpace ℝ (Fin k))
    {R T L d ε K : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hmove : ∀ j t (x : G), x.val ∈ Metric.ball o R → |t| ≤ T →
      dist x.val (P j t x).val ≤ L * |t| + d)
    (hcoord : ∀ j t (x : G), x.val ∈ Metric.ball o R → |t| ≤ T →
      ‖u (P j t x).val - u x.val - t • PiLp.single 2 j 1‖ ≤ ε)
    (hQ : ∀ j t s (x y : G), x.val ∈ Metric.ball o R → y.val ∈ Metric.ball o R →
      |t| ≤ T → |s| ≤ T →
      |(dist (P j t x).val (P j s y).val ^ 2 - ‖u (P j t x).val - u (P j s y).val‖ ^ 2) -
        (dist x.val y.val ^ 2 - ‖u x.val - u y.val‖ ^ 2)| ≤ K)
    (x y : G) (htx : ∀ i, |c i - u x.val i| ≤ T) (hty : ∀ i, |c i - u y.val i| ≤ T)
    (hbx : dist o x.val + ∑ i : Fin k, (L * |c i - u x.val i| + d) < R)
    (hby : dist o y.val + ∑ i : Fin k, (L * |c i - u y.val i| + d) < R) :
    |dist (coordinateCorrection P u c x).val (coordinateCorrection P u c y).val ^ 2 +
      ‖u x.val - u y.val‖ ^ 2 - dist x.val y.val ^ 2| ≤
        (k : ℝ) * K + 4 * ((k : ℝ) * ε) ^ 2 := by
  let j := Fin.ofNat k
  let t := fun i => c (j i) - u x.val (j i)
  let s := fun i => c (j i) - u y.val (j i)
  have hsum (z : G) :
      (∑ i ∈ Finset.range k, (L * |c (j i) - u z.val (j i)| + d)) =
        ∑ i : Fin k, (L * |c i - u z.val i| + d) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [j, coordinate_index_eq]
  have hx := (coordinateCorrection_control P u o c hL hd hmove hcoord x htx hbx).2.2
  have hy := (coordinateCorrection_control P u o c hL hd hmove hcoord y hty hby).2.2
  have hnear : ‖u (coordinateCorrection P u c x).val -
      u (coordinateCorrection P u c y).val‖ ≤ 2 * ((k : ℝ) * ε) := by
    have hh := norm_sub_le (u (coordinateCorrection P u c x).val - c)
      (u (coordinateCorrection P u c y).val - c)
    rw [sub_sub_sub_cancel_right] at hh
    linarith only [hh, hx, hy]
  have hsq : ‖u (coordinateCorrection P u c x).val -
      u (coordinateCorrection P u c y).val‖ ^ 2 ≤ 4 * ((k : ℝ) * ε) ^ 2 := by
    nlinarith only [hnear, norm_nonneg (u (coordinateCorrection P u c x).val -
      u (coordinateCorrection P u c y).val)]
  have hh := coordinateMotionChain_quadratic_control P u o hL hd hmove hQ k j t s x y
    (fun i _ => htx (j i)) (fun i _ => hty (j i)) (hsum x ▸ hbx) (hsum y ▸ hby)
  obtain ⟨hlow, hup⟩ := abs_le.mp hh
  change |dist (coordinateCorrection P u c x).val (coordinateCorrection P u c y).val ^ 2 +
    ‖u x.val - u y.val‖ ^ 2 - dist x.val y.val ^ 2| ≤ _
  change -(↑k * K) ≤ (dist (coordinateCorrection P u c x).val
    (coordinateCorrection P u c y).val ^ 2 - ‖u (coordinateCorrection P u c x).val -
      u (coordinateCorrection P u c y).val‖ ^ 2) -
    (dist x.val y.val ^ 2 - ‖u x.val - u y.val‖ ^ 2) at hlow
  change (dist (coordinateCorrection P u c x).val
    (coordinateCorrection P u c y).val ^ 2 - ‖u (coordinateCorrection P u c x).val -
      u (coordinateCorrection P u c y).val‖ ^ 2) -
    (dist x.val y.val ^ 2 - ‖u x.val - u y.val‖ ^ 2) ≤ ↑k * K at hup
  apply abs_le.mpr
  constructor <;> nlinarith only [hlow, hup, hsq,
    sq_nonneg ‖u (coordinateCorrection P u c x).val - u (coordinateCorrection P u c y).val‖,
    sq_nonneg ((k : ℝ) * ε)]
end RicciFlow.Geometry

namespace RicciFlow.Geometry
open Set WithLp
/-- Actual finite coordinate motions and the squared product comparison
supply product coverage over every retained transverse image. The return
maps need not fix zero-time points: their accumulated zero-time drift is
included explicitly. -/
theorem coordinateCorrection_product_coverage
    {M Y : Type*} [MetricSpace M] [MetricSpace Y] {G : Set M} {k : ℕ} [NeZero k]
    (P : Fin k → ℝ → G → G) (u : M → EuclideanSpace ℝ (Fin k)) (proj : G → Y) (o : M)
    {R T L d ε K E : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hmove : ∀ j t (x : G), x.val ∈ Metric.ball o R → |t| ≤ T →
      dist x.val (P j t x).val ≤ L * |t| + d)
    (hcoord : ∀ j t (x : G), x.val ∈ Metric.ball o R → |t| ≤ T →
      ‖u (P j t x).val - u x.val - t • PiLp.single 2 j 1‖ ≤ ε)
    (hQ : ∀ j t s (x y : G), x.val ∈ Metric.ball o R → y.val ∈ Metric.ball o R →
      |t| ≤ T → |s| ≤ T →
      |(dist (P j t x).val (P j s y).val ^ 2 - ‖u (P j t x).val - u (P j s y).val‖ ^ 2) -
        (dist x.val y.val ^ 2 - ‖u x.val - u y.val‖ ^ 2)| ≤ K)
    (hproduct : ∀ x y : G, x.val ∈ Metric.ball o R → y.val ∈ Metric.ball o R →
      |dist (proj x) (proj y) ^ 2 + ‖u x.val - u y.val‖ ^ 2 - dist x.val y.val ^ 2| ≤ E)
    (x : G) (v : EuclideanSpace ℝ (Fin k)) (ht : ∀ i, |v i - u x.val i| ≤ T)
    (hbudget : dist o x.val + ∑ i : Fin k, (L * |v i - u x.val i| + d) < R) :
    ∃ y : G, y.val ∈ Metric.ball o R ∧
      dist (toLp 2 (u y.val, proj y)) (toLp 2 (v, proj x)) ≤
        (k : ℝ) * ε + Real.sqrt ((k : ℝ) * K + E) + (k : ℝ) * d + Real.sqrt E := by
  let j := Fin.ofNat k
  let t := fun i => v (j i) - u x.val (j i)
  let y := coordinateCorrection P u v x
  let z := coordinateMotionChain P j (fun _ => 0) x k
  have hsum : (∑ i ∈ Finset.range k, (L * |t i| + d)) =
      ∑ i : Fin k, (L * |v i - u x.val i| + d) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [t, j, coordinate_index_eq]
  have hzeroSum : (∑ i ∈ Finset.range k, (L * |(0 : ℝ)| + d)) = (k : ℝ) * d := by simp
  have hzeroBudget : dist o x.val + (k : ℝ) * d < R := by
    have hh : (k : ℝ) * d ≤ ∑ i : Fin k, (L * |v i - u x.val i| + d) := by
      calc
        _ = ∑ _i : Fin k, d := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (by positivity)
    linarith only [hh, hbudget]
  have hx : x.val ∈ Metric.ball o R := by
    rw [Metric.mem_ball, dist_comm]
    have hn : 0 ≤ (k : ℝ) * d := by positivity
    linarith only [hzeroBudget, hn]
  obtain ⟨hy, _, htarget⟩ := coordinateCorrection_control P u o v hL hd hmove hcoord x ht hbudget
  obtain ⟨hzAll, hzx⟩ := coordinateMotionChain_travel_control P o hL hd hmove
    k j (fun _ => 0) x (fun _ _ => by simpa using hT) (hzeroSum ▸ hzeroBudget)
  have hz : z.val ∈ Metric.ball o R := hzAll k le_rfl
  have hzx' : dist z.val x.val ≤ (k : ℝ) * d := by
    rw [dist_comm]
    exact hzx.trans_eq hzeroSum
  have hpair := coordinateMotionChain_quadratic_control P u o hL hd hmove hQ
    k j t (fun _ => 0) x x (fun i _ => ht (j i)) (fun _ _ => by simpa using hT)
      (hsum ▸ hbudget) (hzeroSum ▸ hzeroBudget)
  change |(dist y.val z.val ^ 2 - ‖u y.val - u z.val‖ ^ 2) -
    (dist x.val x.val ^ 2 - ‖u x.val - u x.val‖ ^ 2)| ≤ (k : ℝ) * K at hpair
  simp only [dist_self, sub_self, norm_zero, sub_zero] at hpair
  have hpyz := (abs_le.mp (hproduct y z hy hz)).2
  have hpyzSq : dist (proj y) (proj z) ^ 2 ≤ (k : ℝ) * K + E := by
    linarith only [hpyz, (abs_le.mp hpair).2]
  have hpyzDist : dist (proj y) (proj z) ≤ Real.sqrt ((k : ℝ) * K + E) := by
    have hs := Real.sq_sqrt (show 0 ≤ (k : ℝ) * K + E by positivity)
    have hn := Real.sqrt_nonneg ((k : ℝ) * K + E)
    nlinarith only [hpyzSq, hs, hn, dist_nonneg (x := proj y) (y := proj z)]
  have hpzx := (abs_le.mp (hproduct z x hz hx)).2
  have hpzxSq : dist (proj z) (proj x) ^ 2 ≤ ((k : ℝ) * d) ^ 2 + E := by
    have hs : dist z.val x.val ^ 2 ≤ ((k : ℝ) * d) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hzx' 2
    nlinarith only [hpzx, hs, sq_nonneg ‖u z.val - u x.val‖]
  have hpzxDist : dist (proj z) (proj x) ≤ (k : ℝ) * d + Real.sqrt E := by
    have hs := Real.sq_sqrt hE
    have hn := Real.sqrt_nonneg E
    have hd0 : 0 ≤ (k : ℝ) * d := by positivity
    nlinarith only [hpzxSq, hs, hn, hd0, mul_nonneg hd0 hn,
      dist_nonneg (x := proj z) (y := proj x)]
  have htransverse : dist (proj y) (proj x) ≤
      Real.sqrt ((k : ℝ) * K + E) + (k : ℝ) * d + Real.sqrt E := by
    have hh := dist_triangle (proj y) (proj z) (proj x)
    linarith only [hh, hpyzDist, hpzxDist]
  refine ⟨y, hy, ?_⟩
  have hscalar : dist (u y.val) v ≤ (k : ℝ) * ε := by
    simpa only [dist_eq_norm] using htarget
  have hsumDist : dist (toLp 2 (u y.val, proj y)) (toLp 2 (v, proj x)) ≤
      dist (u y.val) v + dist (proj y) (proj x) := by
    have heq := prod_dist_sq_eq_of_L2 (toLp 2 (u y.val, proj y)) (toLp 2 (v, proj x))
    simp only [toLp_fst, toLp_snd] at heq
    have h₁ : 0 ≤ dist (u y.val) v := dist_nonneg
    have h₂ : 0 ≤ dist (proj y) (proj x) := dist_nonneg
    have h₃ : 0 ≤ dist (toLp 2 (u y.val, proj y)) (toLp 2 (v, proj x)) := dist_nonneg
    nlinarith only [heq, h₁, h₂, h₃, mul_nonneg h₁ h₂]
  linarith only [hsumDist, hscalar, htransverse]
end RicciFlow.Geometry
