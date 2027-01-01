/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Exponential
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.JetBounds

/-! # Exponential interpolation on Euclidean ends

A two-point difference at step exp(−bs/2) recovers a first derivative from exponentially
small values and polynomial second derivative bounds. Iteration gives all fixed orders.
The same statement applies to potential on a ray and to Euclidean Cartesian shells.
-/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace BryantBlueprint

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A second-derivative bound on a closed ball controls the first derivative at its center
by one difference quotient. -/
theorem norm_fderiv_le_of_ball {u : E → F} {x : E} {r P M : ℝ} (hr : 0 < r)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hs : ∀ y ∈ closedBall x r, ContDiffAt ℝ ∞ u y)
    (hu : ∀ y ∈ closedBall x r, ‖u y‖ ≤ P)
    (hD : ∀ y ∈ closedBall x r, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) :
    ‖fderiv ℝ u x‖ ≤ 2 * P / r + M * r := by
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hc := convex_closedBall x r
  have hdiff (y : E) (hy : y ∈ closedBall x r) :
      ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ M * r := by
    apply (hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hs z hz).fderiv_right (m := ∞) le_rfl).differentiableAt (by simp))
      hD hx hy).trans
    apply mul_le_mul_of_nonneg_left _ hM
    exact (dist_eq_norm y x) ▸ hy
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + r • v
  have hyx : y - x = r • v := by simp [y]
  have hn : ‖y - x‖ = r := by simp [hyx, norm_smul, hv, abs_of_pos hr]
  have hy : y ∈ closedBall x r := by rw [mem_closedBall, dist_eq_norm, hn]
  have hh := hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hs z hz).differentiableAt (by simp)) hdiff hx hy
  rw [hn] at hh
  have h1 := norm_sub_le (u y - u x) (u y - u x - fderiv ℝ u x (y - x))
  rw [sub_sub_cancel, hyx, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h1
  rw [hyx, map_smul] at hh
  have h2 := (norm_sub_le (u y) (u x)).trans (add_le_add (hu y hy) (hu x hx))
  have h3 := h1.trans (add_le_add h2 hh)
  rw [← le_div_iff₀' hr] at h3
  apply h3.trans_eq
  field_simp
  ring

/-- Exponentially small values on the exterior measured by a scalar height. -/
def TailExp {X Y : Type*} [Norm Y] (height : X → ℝ) (u : X → Y) : Prop :=
  ∃ C > 0, ∃ b > 0, ∃ S, ∀ x, S < height x → ‖u x‖ ≤ C * Real.exp (-b * height x)

/-- Polynomial bounds for each fixed Cartesian derivative on the same exterior. -/
def TailPolynomialJets (height : E → ℝ) (u : E → F) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∃ S : ℝ, ∀ x, S < height x → ‖iteratedFDeriv ℝ n u x‖ ≤ height x ^ m

private theorem polynomial_le_exp {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∃ S : ℝ, ∀ s, S < s → s ^ m ≤ Real.exp (a * s) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m a ha).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨S, hS⟩ := eventually_atTop.mp hh
  refine ⟨S, fun s hs => ?_⟩
  have hp := (hS s hs.le).le
  change s ^ (m : ℝ) * Real.exp (-a * s) ≤ 1 at hp
  rw [Real.rpow_natCast, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hp
  exact hp

private theorem TailExp.fderiv_of_polynomial {height : E → ℝ} (hl : LipschitzWith 1 height)
    {u : E → F} (hu : TailExp height u) {S : ℝ} (hs : ∀ x, S < height x → ContDiffAt ℝ ∞ u x)
    (hjet : TailPolynomialJets height u) : TailExp height (fderiv ℝ u) := by
  obtain ⟨C, hC, b, hb, U, hU⟩ := hu
  obtain ⟨m, V, hV⟩ := hjet 2
  let a := b / 4
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨Q, hQ⟩ := polynomial_le_exp ha m
  let K := 2 * C * Real.exp b + Real.exp a
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, a, ha, max (max (max U V) (max Q S)) 0 + 1, ?_⟩
  intro x hx
  let t := height x
  have hlower : max (max U V) (max Q S) < t - 1 := by
    linarith only [le_max_left (max (max U V) (max Q S)) 0, hx]
  have ht : 0 < t := by
    linarith only [le_max_right (max (max U V) (max Q S)) 0, hx]
  let r := Real.exp (-(2 * a) * t)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hball (y : E) (hy : y ∈ closedBall x r) :
      t - 1 ≤ height y ∧ height y ≤ t + 1 := by
    have hh := hl.dist_le_mul_of_le (show dist y x ≤ r from hy)
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at hh
    exact ⟨by linarith [le_abs_self (height x - height y), abs_sub_comm (height x) (height y)],
      by linarith [(le_abs_self (height y - height x))]⟩
  have htail (y : E) (hy : y ∈ closedBall x r) :
      max (max U V) (max Q S) < height y := hlower.trans_le (hball y hy).1
  have hs' (y : E) (hy : y ∈ closedBall x r) := hs y
    (((le_max_right Q S).trans (le_max_right _ _)).trans_lt (htail y hy))
  have hU' (y : E) (hy : y ∈ closedBall x r) : ‖u y‖ ≤ C * Real.exp (-b * (t - 1)) := by
    apply (hU y (((le_max_left U V).trans (le_max_left _ _)).trans_lt (htail y hy))).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (hball y hy).1 (neg_nonpos.mpr hb.le))) hC.le
  have hV' (y : E) (hy : y ∈ closedBall x r) :
      ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ Real.exp (a * (t + 1)) := by
    have hH := hV y (((le_max_right U V).trans (le_max_left _ _)).trans_lt (htail y hy))
    have hh := hQ (height y) (((le_max_left Q S).trans (le_max_right _ _)).trans_lt (htail y hy))
    calc
      _ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ u) y‖ := (norm_iteratedFDeriv_one _).symm
      _ = ‖iteratedFDeriv ℝ 2 u y‖ := norm_iteratedFDeriv_fderiv
      _ ≤ _ := hH.trans (hh.trans (by gcongr; exact (hball y hy).2))
  apply (norm_fderiv_le_of_ball hr (by positivity) (by positivity) hs' hU' hV').trans
  have he₁ : Real.exp (-b * (t - 1)) / r = Real.exp b * Real.exp (-(2 * a) * t) := by
    rw [← Real.exp_sub, ← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have he₂ : Real.exp (a * (t + 1)) * r = Real.exp a * Real.exp (-a * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have he₃ : Real.exp (-(2 * a) * t) ≤ Real.exp (-a * t) := Real.exp_le_exp.mpr (by nlinarith)
  change 2 * (C * Real.exp (-b * (t - 1))) / r + _ ≤ K * Real.exp (-a * t)
  rw [show 2 * (C * Real.exp (-b * (t - 1))) / r =
    2 * C * (Real.exp (-b * (t - 1)) / r) by ring, he₁, he₂]
  dsimp only [K]
  rw [add_mul, ← mul_assoc]
  gcongr

/-- A smooth exterior function with polynomial jets and exponentially small values
has exponentially small derivatives of every fixed order on that same exterior. -/
theorem tailExp_iteratedFDeriv {height : E → ℝ} (hl : LipschitzWith 1 height)
    {u : E → F} (hu : TailExp height u) {S : ℝ} (hs : ∀ x, S < height x → ContDiffAt ℝ ∞ u x)
    (hjet : TailPolynomialJets height u) (n : ℕ) :
    TailExp height (iteratedFDeriv ℝ n u) := by
  induction n generalizing F with
  | zero => simpa only [TailExp, norm_iteratedFDeriv_zero] using hu
  | succ n ih =>
    have hd := hu.fderiv_of_polynomial hl hs hjet
    have hjs : TailPolynomialJets height (fderiv ℝ u) := by
      intro j
      simpa only [norm_iteratedFDeriv_fderiv] using hjet (j + 1)
    have hh := ih hd (fun x hx => (hs x hx).fderiv_right (m := ∞) le_rfl) hjs
    simpa only [TailExp, norm_iteratedFDeriv_fderiv] using hh

end BryantBlueprint
