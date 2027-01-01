/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Real.Sqrt

/-!
# Exhaustion by the linear radial cutoff

At a negative minimum of a radial cutoff times the scalar, Hamilton's identity
bounds the speed on the entire smaller ball by the speed at the contact point.
After multiplication by the cutoff gap the speed costs a square root of the
unknown. Absorbing that term gives a bound growing only linearly in the radius.
-/
open Set Metric Filter
open scoped Topology
namespace BryantBlueprint.SphericalEnd
variable {X : Type*} [MetricSpace X]

/-- A negative minimum of the cutoff scalar bounds the scalar below throughout
the ball reaching the contact point. -/
theorem scalar_le_on_contact_ball {S : X → ℝ} {o x : X} {T : ℝ}
    (hT : dist o x < T) (hx : S x < 0)
    (hmin : IsMinOn (fun y => (T - dist o y) ^ 2 * S y) (closedBall o T) x)
    (y : X) (hy : dist o y ≤ dist o x) : S x ≤ S y := by
  have hm := hmin (show y ∈ closedBall o T by simpa [dist_comm] using hy.trans hT.le)
  change (T-dist o x)^2*S x ≤ (T - dist o y) ^ 2 * S y at hm
  have hb := pow_le_pow_left₀ (sub_nonneg.mpr hT.le) (sub_le_sub_left hy T) 2
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos (sub_pos.mpr (hy.trans_lt hT)))).mp
    ((mul_le_mul_of_nonpos_right hb hx.le).trans hm)

/-- Distance-cutoff comparison with the Hamilton speed at the contact point
already implies nonnegativity; no initial scalar lower bound is required. -/
theorem scalar_nonneg_of_negative_cutoff_contacts [ProperSpace X]
    (S : X → ℝ) (hS : Continuous S) (o : X) (hO : 0 < S o) {E : ℝ} (hE : 0 ≤ E)
    (hcontact : ∀ (T : ℝ) (x : X), dist o x < T → S x < 0 →
      IsMinOn (fun y => (T - dist o y) ^ 2 * S y) (closedBall o T) x →
      (T - dist o x) ^ 2 * (-S x) ≤ 4 * (T - dist o x) * (6 / dist o x + Real.sqrt (E - S x)) + 12)
    (p : X) : 0 ≤ S p := by
  by_contra! hp
  obtain ⟨a,ha,hpos⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hS).mem_nhds hO)
  let K := 48/a + 8*Real.sqrt E + 40
  let T := max (2*dist o p) (max 1 (4*K/(-S p))) + 1
  have ht₁ : 1 ≤ T := by
    dsimp [T]
    linarith [le_max_left 1 (4*K/(-S p)),le_max_right (2*dist o p) (max 1 (4*K/(-S p)))]
  have ht₂ : 2*dist o p < T := (le_max_left _ _).trans_lt (lt_add_one _)
  have ht₃ : 4*K/(-S p) < T := (le_max_right _ _).trans
    (le_max_right _ _) |>.trans_lt (lt_add_one _)
  have hpT : p ∈ closedBall o T := by
    rw [mem_closedBall,dist_comm]
    linarith [show 0 ≤ dist o p from dist_nonneg]
  let F := fun y => (T - dist o y) ^ 2 * S y
  have hc : Continuous F :=
    ((continuous_const.sub (continuous_const.dist continuous_id)).pow 2).mul hS
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall o T).exists_isMinOn ⟨p,hpT⟩ hc.continuousOn
  have hmp := hmin hpT
  have hpneg : F p < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith [show 0 ≤ dist o p from dist_nonneg])) hp
  have hxneg : F x < 0 := hmp.trans_lt hpneg
  let r := dist o x
  let b := T-r
  have hrt : r ≤ T := by simpa [r,dist_comm] using hx
  have hrt' : r < T := lt_of_le_of_ne hrt fun h => by
    change (T-r)^2*S x < 0 at hxneg
    simp [h] at hxneg
  have hb : 0 < b := sub_pos.mpr hrt'
  have hRx : S x < 0 := by
    by_contra! h
    exact hxneg.not_ge (mul_nonneg (sq_nonneg _) h)
  have har : a ≤ r := by
    by_contra! hh
    have hh' : x ∈ ball o a := by simpa [dist_comm,r] using hh
    exact hRx.not_ge (le_of_lt (hpos hh'))
  have hr : 0 < r := ha.trans_le har
  have hbT : b ≤ T := sub_le_self _ dist_nonneg
  have hu := hcontact T x hrt' hRx hmin
  change b^2*(-S x) ≤ 4*b*(6/r+Real.sqrt (E-S x))+12 at hu
  let U := b^2*(-S x)
  have hU : 0 ≤ U := mul_nonneg (sq_nonneg _) (neg_nonneg.mpr hRx.le)
  have hsplit : b*Real.sqrt (E-S x) ≤ T*Real.sqrt E + Real.sqrt U := by
    have h1 : Real.sqrt (E-S x) ≤ Real.sqrt E+Real.sqrt (-S x) := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [Real.sq_sqrt hE,Real.sq_sqrt (neg_nonneg.mpr hRx.le),
          mul_nonneg (Real.sqrt_nonneg E) (Real.sqrt_nonneg (-S x))]
    have h2 : Real.sqrt U = b*Real.sqrt (-S x) := by
      dsimp only [U]
      rw [Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb.le]
    rw [h2]
    calc
      _ ≤ b*(Real.sqrt E+Real.sqrt (-S x)) := mul_le_mul_of_nonneg_left h1 hb.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hbT (Real.sqrt_nonneg E)]
  have hrat : b*(6/r) ≤ T*(6/a) := mul_le_mul hbT (div_le_div_of_nonneg_left (by norm_num) ha har)
    (by positivity) (by linarith)
  have hsq := Real.sq_sqrt hU
  have habsorb : 4*Real.sqrt U ≤ U/2+8 := by nlinarith [sq_nonneg (Real.sqrt U - 4)]
  have hUle : U ≤ K*T := by
    change U ≤ _ at hu
    dsimp only [K]
    rw [show 48/a = 8*(6/a) by ring]
    nlinarith only [hu,hsplit,hrat,habsorb,ht₁]
  have hpU : (T-dist o p)^2*(-S p) ≤ U := by
    change b^2*S x ≤ (T-dist o p)^2*S p at hmp
    dsimp [U]
    linarith
  have hhalf := pow_le_pow_left₀ (by linarith : 0 ≤ T/2)
    (by linarith : T/2 ≤ T-dist o p) 2
  have hpbound := (mul_le_mul_of_nonneg_right hhalf (neg_nonneg.mpr hp.le)).trans (hpU.trans hUle)
  have hbig := (div_lt_iff₀ (neg_pos.mpr hp)).mp ht₃
  nlinarith only [hpbound,mul_lt_mul_of_pos_right hbig (by linarith : 0 < T)]

end BryantBlueprint.SphericalEnd
