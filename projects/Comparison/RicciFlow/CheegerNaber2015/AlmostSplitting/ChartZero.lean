/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.CoarseCoordinates
import RicciFlow.CheegerNaber2015.AlmostSplitting.RemoteProjection
import RicciFlow.CheegerNaber2015.AlmostSplitting.StableZero

/-!
# Lifting exact fiber points through a local Euclidean chart

The metric approximation may be discontinuous and the horizontal disk need
only be approximately covered. An additive-Lipschitz repair of the chosen
preimages in chart coordinates gives a genuine continuous disk on which
Brouwer's theorem supplies an exact zero of the source map.
-/

noncomputable section

open Set Metric WithLp
open scoped NNReal

namespace WithLp

/-- The sum of the two factor distances bounds the Euclidean product distance. -/
theorem prod_dist_L2_le_add {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x y : WithLp 2 (X × Y)) : dist x y ≤ dist x.fst y.fst + dist x.snd y.snd := by
  apply (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mp
  rw [prod_dist_sq_eq_of_L2]
  nlinarith [mul_nonneg (dist_nonneg (x := x.fst) (y := y.fst))
    (dist_nonneg (x := x.snd) (y := y.snd))]

end WithLp

namespace DifferentialGeometry

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A horizontal target disk coarsely covered inside the smaller source chart
contains, up to the stated target error, an exact zero of the continuous
source tuple. Both chart radii, the distortion, and the label error are explicit. -/
theorem exists_chart_zero_near_product_fiber {n k : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (F : Euc n → WithLp 2 (Euc k × Y)) (u : Euc n → Euc k) (s : Y)
    {a A r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (C : ℝ≥0)
    (hlo : ∀ x ∈ closedBall (0 : Euc n) a, ∀ y ∈ closedBall (0 : Euc n) a,
      dist x y ≤ C * (dist (F x) (F y) + δ))
    (hup : ∀ x ∈ ball (0 : Euc n) A, ∀ y ∈ ball (0 : Euc n) A,
      dist (F x) (F y) ≤ C * dist x y + δ)
    (hu : ContinuousOn u (ball (0 : Euc n) A))
    (hlabel : ∀ x ∈ ball (0 : Euc n) A, dist (u x) (F x).fst ≤ δ)
    (hd : ∀ z : closedBall (0 : Euc k) 1, ∃ x ∈ closedBall (0 : Euc n) a,
      dist (F x) (toLp 2 (r • z.val, s)) ≤ δ)
    (hroom : a + Real.sqrt n * (3 * C * δ) < A)
    (hacc : C * (Real.sqrt n * (3 * C * δ)) + 3 * δ ≤ r) :
    ∃ x ∈ ball (0 : Euc n) A, u x = 0 ∧
      dist (F x) (toLp 2 (0, s)) ≤ C * (Real.sqrt n * (3 * C * δ)) + 3 * δ := by
  let γ := fun z : closedBall (0 : Euc k) 1 => toLp 2 (r • z.val, s)
  have hγ (x y : closedBall (0 : Euc k) 1) : dist (γ x) (γ y) = r * dist x y := by
    rw [show dist (γ x) (γ y) = dist (r • x.val) (r • y.val) from dist_toLp_same_transverse ..,
      dist_smul₀, Real.norm_eq_abs, abs_of_pos hr, Subtype.dist_eq]
  choose b hb hdb using hd
  have he (x y : closedBall (0 : Euc k) 1) : dist (F (b x)) (F (b y)) ≤ r * dist x y + 2 * δ := by
    have h := dist_dist_dist_le (F (b x)) (F (b y)) (γ x) (γ y)
    rw [Real.dist_eq, hγ] at h
    linarith [(abs_le.mp h).2, hdb x, hdb y]
  let K : ℝ≥0 := C * ⟨r, hr.le⟩
  have hbc (x y : closedBall (0 : Euc k) 1) : dist (b x) (b y) ≤ K * dist x y + 3 * C * δ := by
    change dist (b x) (b y) ≤ (C : ℝ) * r * dist x y + 3 * C * δ
    have hh := mul_le_mul_of_nonneg_left (he x y) C.coe_nonneg
    linarith [hlo _ (hb x) _ (hb y)]
  obtain ⟨c, hc, hcb⟩ := exists_continuous_euclidean_of_coarse_bound b K
    (show 0 ≤ 3 * (C : ℝ) * δ by positivity) hbc
  let e := Real.sqrt n * (3 * C * δ)
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hbin (z) : b z ∈ ball (0 : Euc n) A :=
    (mem_closedBall.mp (hb z)).trans_lt (by linarith)
  have hcin (z) : c z ∈ ball (0 : Euc n) A := by
    have h := dist_triangle (c z) (b z) 0
    exact lt_of_le_of_lt h (by linarith [hcb z, mem_closedBall.mp (hb z)])
  have hFc (z) : dist (F (c z)) (γ z) ≤ C * e + 2 * δ := by
    have hh := hup _ (hcin z) _ (hbin z)
    have hm := mul_le_mul_of_nonneg_left (hcb z) C.coe_nonneg
    have ht := dist_triangle (F (c z)) (F (b z)) (γ z)
    have hv : dist (F (b z)) (γ z) ≤ δ := hdb z
    change (C : ℝ) * dist (c z) (b z) ≤ C * e at hm
    linarith
  have hcoord (z) : dist (u (c z)) (r • z.val) ≤ r := by
    have h := (dist_fst_le (F (c z)) (γ z)).trans (hFc z)
    change dist (F (c z)).fst (r • z.val) ≤ C * e + 2 * δ at h
    linarith [dist_triangle (u (c z)) (F (c z)).fst (r • z.val), hlabel _ (hcin z)]
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_zero_in_disk_of_coordinate_approximation u c hr
    (hu.comp_continuous hc hcin) hcoord
  refine ⟨c z, hcin z, hz, ?_⟩
  have hh := hlabel _ (hcin z)
  rw [hz, dist_comm] at hh
  have hs := (dist_snd_le (F (c z)) (γ z)).trans (hFc z)
  change dist (F (c z)).snd s ≤ C * e + 2 * δ at hs
  exact (prod_dist_L2_le_add (F (c z)) (toLp 2 (0, s))).trans
    (by change dist (F (c z)).fst 0 + dist (F (c z)).snd s ≤ C * e + 3 * δ; linarith)

end DifferentialGeometry
