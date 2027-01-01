/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.GaussianParameters
import RicciFlow.Bamler.Kernel.BootstrapConstants
import Mathlib.Topology.Order.OrderClosed

/-!
# Numerical closure of the normalized Gaussian bootstrap

The threshold is fixed before all geometric variables. The improvement
uses the genuine product split, the empty-set alternative, and approximate
distance pairs carrying the trial bound and center-transport inequality.
It does not assume a Gaussian improvement or an attained set distance.

This is the numerical stage of Bamler I, arXiv:2008.07093v3,
`Lem_Gaussian_estimate`. Actual kernel production and parabolic scaling are
separate geometric obligations.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
open RicciFlow.Bamler.Variance

namespace RicciFlow.Bamler.HeatKernelBootstrap

private def interpolationLogBound (n : ℕ) (B a H θ β D : ℝ) : ℝ :=
  Real.log (8 * B ^ 2) + β * Real.log (16 / θ ^ n) +
    2 * (1 + β) * Real.sqrt (a / θ) * Real.sqrt H +
    100 * (1 + β) ^ 2 * (a / θ) / ((1 + β) * β / D) +
    12 * H * θ * (1 + β) ^ 3 / (β * D)

/-- An explicit coefficient threshold for the normalized Gaussian
improvement. The logarithmic final term is the positive-domain expression
`(G / α^(1+β))^(1/(1-β))`; the added one supplies a strict contradiction
margin at every permitted parameter value. -/
def gaussianProductThreshold (n : ℕ) (ε Q κ α : ℝ) : ℝ :=
  let β := gaussianInterpolationParameter ε
  let θ := gaussianTimeParameter ε Q κ
  let D := 8 + ε / 2
  let a := (n : ℝ) / 2 + κ
  let H := Hn n
  let U := kernelBound n κ
  let B := U / θ ^ ((n : ℝ) / 2)
  let T := 12 * B ^ 2 * Real.exp ((28 * a + H) / θ)
  let F := 2 * B * U * Real.exp (2 * a / θ)
  1 + max (U ^ 2 * Real.exp (H / D) / α)
    (max (2 * T / α) (max (F / α)
      (Real.exp ((interpolationLogBound n B a H θ β D -
        (1 + β) * Real.log α) / (1 - β)))))

/-- The explicit threshold is greater than one on its natural domain. -/
theorem one_lt_gaussianProductThreshold {n : ℕ} {ε Q κ α : ℝ}
    (hn : 0 < n) (hκ : 0 ≤ κ) (hα : 0 < α) :
    1 < gaussianProductThreshold n ε Q κ α := by
  have hU := kernelBound_pos hn hκ
  have hm : 0 < kernelBound n κ ^ 2 * Real.exp (Hn n / (8 + ε / 2)) / α :=
    div_pos (mul_pos (sq_pos_of_pos hU) (Real.exp_pos _)) hα
  change 1 < 1 + _
  exact lt_add_of_pos_right 1 (hm.trans_le (le_max_left _ _))

/-- The threshold depends continuously on the positive slack, trial width,
positive improvement factor and nonnegative scalar deficit. Continuity is
on the natural parameter domain, including its scalar-deficit boundary. -/
theorem continuousOn_gaussianProductThreshold {n : ℕ} (hn : 0 < n) :
    ContinuousOn
      (fun p : ℝ × ℝ × ℝ × ℝ => gaussianProductThreshold n p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 < p.2.2.2} := by
  let Ω : Set (ℝ × ℝ × ℝ × ℝ) :=
    {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 < p.2.2.2}
  let β := fun p : ℝ × ℝ × ℝ × ℝ => gaussianInterpolationParameter p.1
  let θ := fun p : ℝ × ℝ × ℝ × ℝ => gaussianTimeParameter p.1 p.2.1 p.2.2.1
  let D := fun p : ℝ × ℝ × ℝ × ℝ => 8 + p.1 / 2
  let a := fun p : ℝ × ℝ × ℝ × ℝ => (n : ℝ) / 2 + p.2.2.1
  let U := fun p : ℝ × ℝ × ℝ × ℝ => kernelBound n p.2.2.1
  let B := fun p => U p / θ p ^ ((n : ℝ) / 2)
  have hUall : ContinuousOn U Ω :=
    (continuousOn_kernelBound hn).comp' continuous_snd.snd.fst.continuousOn
      (fun p hp => hp.2.2.1)
  intro p hp
  have hβp : 0 < β p := (gaussianInterpolationParameter_bounds hp.1).1
  have hβp1 : β p < 1 := by
    have hh : β p ≤ 1 / 2 := (gaussianInterpolationParameter_bounds hp.1).2.1
    linarith only [hh]
  have hθp : 0 < θ p := (gaussianTimeParameter_bounds hp.1 hp.2.1 hp.2.2.1).1
  have hDp : 0 < D p := by dsimp [D]; linarith only [hp.1]
  have hUp : 0 < U p := kernelBound_pos hn hp.2.2.1
  have hBp : 0 < B p := div_pos hUp (Real.rpow_pos_of_pos hθp _)
  have hαp : 0 < p.2.2.2 := hp.2.2.2
  have hβc : ContinuousWithinAt β Ω p :=
    (continuous_gaussianInterpolationParameter.continuousAt.comp
      continuousAt_fst).continuousWithinAt
  have hmap : ContinuousAt
      (fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.1)) p := by fun_prop
  have hθc : ContinuousWithinAt θ Ω p :=
    ((continuousAt_gaussianTimeParameter hp.1 hp.2.1 hp.2.2.1).comp_of_eq
      hmap rfl).continuousWithinAt
  have hDc : ContinuousWithinAt D Ω p := by dsimp [D]; fun_prop
  have hac : ContinuousWithinAt a Ω p := by dsimp [a]; fun_prop
  have hUc : ContinuousWithinAt U Ω p := hUall p hp
  have hBc : ContinuousWithinAt B Ω p :=
    hUc.div (hθc.rpow_const (Or.inl hθp.ne')) (Real.rpow_pos_of_pos hθp _).ne'
  have hαc : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2) Ω p := by
    fun_prop
  have hβsum : ContinuousWithinAt (fun q => 1 + β q) Ω p :=
    continuousWithinAt_const.add hβc
  have hratio : ContinuousWithinAt (fun q => a q / θ q) Ω p := hac.div hθc hθp.ne'
  have hc : ContinuousWithinAt (fun q => (1 + β q) * β q / D q) Ω p :=
    (hβsum.mul hβc).div hDc hDp.ne'
  have hcp : 0 < (1 + β p) * β p / D p := by positivity
  have hlogG : ContinuousWithinAt
      (fun q => interpolationLogBound n (B q) (a q) (Hn n) (θ q) (β q) (D q)) Ω p := by
    unfold interpolationLogBound
    have h₁ := ((hBc.pow 2).const_mul 8).log (show 8 * B p ^ 2 ≠ 0 by positivity)
    have h₂ := hβc.mul
      ((continuousWithinAt_const.div (hθc.pow n) (pow_ne_zero n hθp.ne')).log
        (show (16 : ℝ) / θ p ^ n ≠ 0 by positivity))
    have h₃ := ((hβsum.const_mul 2).mul hratio.sqrt).mul
      (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ × ℝ × ℝ × ℝ =>
        Real.sqrt (Hn n)) Ω p)
    have h₄ := (((hβsum.pow 2).const_mul 100).mul hratio).div hc hcp.ne'
    have h₅ := ((hθc.const_mul (12 * Hn n)).mul (hβsum.pow 3)).div (hβc.mul hDc)
      (mul_pos hβp hDp).ne'
    exact (((h₁.add h₂).add h₃).add h₄).add h₅
  have hM₁ : ContinuousWithinAt
      (fun q => U q ^ 2 * Real.exp (Hn n / D q) / q.2.2.2) Ω p :=
    ((hUc.pow 2).mul (continuousWithinAt_const.div hDc hDp.ne').rexp).div hαc hαp.ne'
  have hT : ContinuousWithinAt
      (fun q => 12 * B q ^ 2 * Real.exp ((28 * a q + Hn n) / θ q)) Ω p :=
    ((hBc.pow 2).const_mul 12).mul
      (((hac.const_mul 28).add continuousWithinAt_const).div hθc hθp.ne').rexp
  have hM₂ := (hT.const_mul 2).div hαc hαp.ne'
  have hF : ContinuousWithinAt
      (fun q => 2 * B q * U q * Real.exp (2 * a q / θ q)) Ω p :=
    ((hBc.const_mul 2).mul hUc).mul ((hac.const_mul 2).div hθc hθp.ne').rexp
  have hM₃ := hF.div hαc hαp.ne'
  have hM₄ := ((hlogG.sub (hβsum.mul (hαc.log hαp.ne'))).div
    (continuousWithinAt_const.sub hβc) (sub_pos.mpr hβp1).ne').rexp
  exact continuousWithinAt_const.add (hM₁.max (hM₂.max (hM₃.max hM₄)))

private theorem far_error_le {B a H θ d : ℝ}
    (ha : 0 ≤ a) (hH : 0 ≤ H) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    8 * B ^ 2 * Real.exp
        (Real.sqrt (a / θ) * (Real.sqrt H + 10 * d) +
          2 * a / θ - 81 * d ^ 2 / 8) +
      4 * B ^ 2 * Real.exp (4 * a / θ - 81 * d ^ 2 / 4) ≤
        12 * B ^ 2 * Real.exp ((28 * a + H) / θ) * Real.exp (-d ^ 2) := by
  have haθ : 0 ≤ a / θ := div_nonneg ha hθ.le
  have hs := Real.sq_sqrt haθ
  have hHsq := Real.sq_sqrt hH
  have hYoung₁ : 10 * Real.sqrt (a / θ) * d ≤ d ^ 2 + 25 * (a / θ) := by
    nlinarith only [sq_nonneg (d - 5 * Real.sqrt (a / θ)), hs]
  have hYoung₂ : Real.sqrt (a / θ) * Real.sqrt H ≤ ((a / θ) + H) / 2 := by
    nlinarith only [sq_nonneg (Real.sqrt (a / θ) - Real.sqrt H), hs, hHsq]
  have hHθ : H / 2 ≤ H / θ := by
    apply (le_div_iff₀ hθ).mpr
    have hh := mul_le_mul_of_nonneg_left hθ1 hH
    nlinarith only [hh, hH]
  have he₁ :
      Real.sqrt (a / θ) * (Real.sqrt H + 10 * d) + 2 * a / θ - 81 * d ^ 2 / 8 ≤
        (28 * a + H) / θ - d ^ 2 := by
    have he : (28 * a + H) / θ = 28 * (a / θ) + H / θ := by ring
    rw [he]
    simp only [div_eq_mul_inv] at hYoung₁ hYoung₂ hHθ haθ ⊢
    nlinarith only [hYoung₁, hYoung₂, hHθ, haθ, sq_nonneg d]
  have he₂ : 4 * a / θ - 81 * d ^ 2 / 4 ≤ (28 * a + H) / θ - d ^ 2 := by
    have he : (28 * a + H) / θ = 28 * (a / θ) + H / θ := by ring
    rw [he]
    have hh : 0 ≤ H / θ := div_nonneg hH hθ.le
    simp only [div_eq_mul_inv] at haθ hh ⊢
    nlinarith only [haθ, hh, sq_nonneg d]
  calc
    _ ≤ 8 * B ^ 2 * Real.exp ((28 * a + H) / θ - d ^ 2) +
        4 * B ^ 2 * Real.exp ((28 * a + H) / θ - d ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he₁) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he₂) (by positivity))
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

private theorem transport_sq {β H θ d ℓ e₁ e₂ : ℝ}
    (hβ : 0 < β) (hH : 0 ≤ H) (hθ : 0 ≤ θ)
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (ht : d ≤ ℓ + e₁ + e₂ + 2 * Real.sqrt (H * θ)) :
    β * d ^ 2 ≤ β * (1 + β) * ℓ ^ 2 +
      3 * (1 + β) * (e₁ ^ 2 + e₂ ^ 2 + 4 * H * θ) := by
  let v := e₁ + e₂ + 2 * Real.sqrt (H * θ)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hd' : d ≤ ℓ + v := by dsimp only [v]; linarith only [ht]
  have hsq := (sq_le_sq₀ hd (add_nonneg hℓ hv)).mpr hd'
  have hs : v ^ 2 ≤ 3 * (e₁ ^ 2 + e₂ ^ 2 + 4 * H * θ) := by
    have hr := Real.sq_sqrt (mul_nonneg hH hθ)
    dsimp only [v]
    nlinarith only [sq_nonneg (e₁ - e₂),
      sq_nonneg (e₁ - 2 * Real.sqrt (H * θ)),
      sq_nonneg (e₂ - 2 * Real.sqrt (H * θ)), hr]
  have hb := mul_le_mul_of_nonneg_left hsq hβ.le
  have hc := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 + β by positivity)
  nlinarith only [hb, hc, sq_nonneg (β * ℓ - v)]

private theorem transport_exponent_le {β H θ D Q d ℓ e₁ e₂ : ℝ}
    (hβ : 0 < β) (hH : 0 ≤ H) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hD : 0 < D)
    (hcoeff₁ : (1 + β) ^ 3 / D ≤ 1 / 8)
    (hcoeff₂ : 3 * (1 + β) ^ 3 / (β * D) ≤ β / (θ * Q))
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (ht : d ≤ ℓ + e₁ + e₂ + 2 * Real.sqrt (H * θ)) :
    (1 + β) * d ^ 2 / D - ℓ ^ 2 / (8 * (1 - θ)) -
        β * (e₁ ^ 2 + e₂ ^ 2) / (Q * θ) ≤
      -((1 + β) * β / D) * d ^ 2 +
        12 * H * θ * (1 + β) ^ 3 / (β * D) := by
  have hquad := transport_sq hβ hH hθ.le hd hℓ he₁ he₂ ht
  have hmult := mul_le_mul_of_nonneg_left hquad
    (show 0 ≤ (1 + β) ^ 2 / (β * D) by positivity)
  have hnorm :
      (1 + β) ^ 2 * d ^ 2 / D ≤
        (1 + β) ^ 3 / D * ℓ ^ 2 +
          3 * (1 + β) ^ 3 / (β * D) * (e₁ ^ 2 + e₂ ^ 2) +
          12 * H * θ * (1 + β) ^ 3 / (β * D) := by
    convert hmult using 1 <;> field_simp
    ring
  have hgap : (0 : ℝ) < 8 * (1 - θ) := by positivity
  have hinv : (1 : ℝ) / 8 ≤ 1 / (8 * (1 - θ)) := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hgap).mpr
    linarith only [hθ]
  have hℓcoeff := mul_le_mul_of_nonneg_right (hcoeff₁.trans hinv) (sq_nonneg ℓ)
  have hecoeff := mul_le_mul_of_nonneg_right hcoeff₂
    (add_nonneg (sq_nonneg e₁) (sq_nonneg e₂))
  have he :
      (1 + β) * d ^ 2 / D =
        -((1 + β) * β / D) * d ^ 2 + (1 + β) ^ 2 * d ^ 2 / D := by ring
  rw [he]
  have hcomm : β * (e₁ ^ 2 + e₂ ^ 2) / (Q * θ) =
      β / (θ * Q) * (e₁ ^ 2 + e₂ ^ 2) := by ring
  rw [hcomm]
  simp only [div_eq_mul_inv] at hnorm hℓcoeff hecoeff ⊢
  nlinarith only [hnorm, hℓcoeff, hecoeff]

private theorem linear_exponent_le {a H θ β D d : ℝ}
    (ha : 0 ≤ a) (hθ : 0 < θ) (hβ : 0 < β) (hD : 0 < D) :
    -((1 + β) * β / D) * d ^ 2 +
        2 * (1 + β) * (Real.sqrt (a / θ) * (Real.sqrt H + 10 * d)) ≤
      2 * (1 + β) * Real.sqrt (a / θ) * Real.sqrt H +
        100 * (1 + β) ^ 2 * (a / θ) / ((1 + β) * β / D) := by
  let c := (1 + β) * β / D
  have hc : 0 < c := by dsimp [c]; positivity
  have hs := Real.sq_sqrt (div_nonneg ha hθ.le)
  have hh := sq_nonneg (c * d - 10 * (1 + β) * Real.sqrt (a / θ))
  have hb : -c * d ^ 2 + 20 * (1 + β) * Real.sqrt (a / θ) * d ≤
      100 * (1 + β) ^ 2 * (a / θ) / c := by
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hh, hs]
  change -c * d ^ 2 + _ ≤ _ + _ / c
  nlinarith only [hb]

private theorem log_interpolation_le
    {n : ℕ} {p B Z α β θ D d s ℓ e₁ e₂ H a Q : ℝ}
    (hp : 0 < p) (hB : 0 < B) (hZ : 0 < Z) (hα : 0 < α)
    (hβ : 0 < β) (hθ : 0 < θ) (hθ1 : θ < 1) (hD : 0 < D)
    (hH : 0 ≤ H) (ha : 0 ≤ a)
    (hcoeff₁ : (1 + β) ^ 3 / D ≤ 1 / 8)
    (hcoeff₂ : 3 * (1 + β) ^ 3 / (β * D) ≤ β / (θ * Q))
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (htransport : d ≤ ℓ + e₁ + e₂ + 2 * Real.sqrt (H * θ))
    (hlower : α * Z * Real.exp (-d ^ 2 / D) ≤ p)
    (hnear : p ≤ 8 * B ^ 2 *
      Real.exp (2 * (Real.sqrt (a / θ) * (Real.sqrt H + 10 * d)) -
        s ^ 2 / (8 * (1 - θ))))
    (htrial : p ≤ 16 * Z ^ 2 / θ ^ n *
      Real.exp (2 * (Real.sqrt (a / θ) * (Real.sqrt H + 10 * d)) -
        (e₁ ^ 2 + e₂ ^ 2) / (Q * θ))) :
    (1 + β) * Real.log α + (1 - β) * Real.log Z ≤
      interpolationLogBound n B a H θ β D +
        (ℓ ^ 2 - s ^ 2) / (8 * (1 - θ)) := by
  let L := Real.sqrt (a / θ) * (Real.sqrt H + 10 * d)
  have hlow := Real.log_le_log
    (mul_pos (mul_pos hα hZ) (Real.exp_pos _)) hlower
  rw [Real.log_mul (mul_pos hα hZ).ne' (Real.exp_ne_zero _),
    Real.log_mul hα.ne' hZ.ne', Real.log_exp] at hlow
  have hnl := Real.log_le_log hp hnear
  rw [Real.log_mul (show 8 * B ^ 2 ≠ 0 by positivity) (Real.exp_ne_zero _),
    Real.log_exp] at hnl
  have htl := Real.log_le_log hp htrial
  rw [show 16 * Z ^ 2 / θ ^ n = (16 / θ ^ n) * Z ^ 2 by ring,
    Real.log_mul (show (16 / θ ^ n) * Z ^ 2 ≠ 0 by positivity) (Real.exp_ne_zero _),
    Real.log_mul (show (16 : ℝ) / θ ^ n ≠ 0 by positivity) (pow_ne_zero 2 hZ.ne'),
    Real.log_pow, Real.log_exp] at htl
  have hβlow := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 1 + β by positivity)
  have hβtrial := mul_le_mul_of_nonneg_left htl hβ.le
  have hlog :
      (1 + β) * Real.log α + (1 - β) * Real.log Z ≤
        Real.log (8 * B ^ 2) + β * Real.log (16 / θ ^ n) +
          (1 + β) * d ^ 2 / D + 2 * (1 + β) * L -
          s ^ 2 / (8 * (1 - θ)) - β * (e₁ ^ 2 + e₂ ^ 2) / (Q * θ) := by
    dsimp only [L]
    simp only [div_eq_mul_inv] at hnl hβlow hβtrial ⊢
    nlinarith only [hnl, hβlow, hβtrial]
  have ht := transport_exponent_le hβ hH hθ hθ1 hD hcoeff₁ hcoeff₂
    hd hℓ he₁ he₂ htransport
  have hl := linear_exponent_le (H := H) (d := d) ha hθ hβ hD
  dsimp only [interpolationLogBound]
  dsimp only [L] at hlog
  simp only [div_eq_mul_inv] at hlog ht hl ⊢
  nlinarith only [hlog, ht, hl]

/-- The numerical Gaussian bootstrap improves the coefficient to `α * Z`.
The inputs are the actual product split and either its empty-set error
bound or approximate distance pairs with the trial and transport bounds.
All these ingredients are proper estimates used in the source proof;
none assumes the improved Gaussian conclusion. -/
theorem gaussian_product_improvement
    {n : ℕ} {ε Q κ α Z p d s : ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hQ : 0 < Q) (hκ : 0 ≤ κ) (hα : 0 < α)
    (hZ : gaussianProductThreshold n ε Q κ α ≤ Z)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hp : p ≤ kernelBound n κ ^ 2) :
    let θ := gaussianTimeParameter ε Q κ
    let a := (n : ℝ) / 2 + κ
    let H := Hn n
    let U := kernelBound n κ
    let B := U / θ ^ ((n : ℝ) / 2)
    let L := Real.sqrt (a / θ) * (Real.sqrt H + 10 * d)
    (Real.sqrt H ≤ d →
      p ≤ 4 * B ^ 2 * Real.exp (2 * L - s ^ 2 / (8 * (1 - θ))) +
        (8 * B ^ 2 * Real.exp (L + 2 * a / θ - 81 * d ^ 2 / 8) +
          4 * B ^ 2 * Real.exp (4 * a / θ - 81 * d ^ 2 / 4))) →
    (Real.sqrt H ≤ d →
      (p ≤ 2 * B * U * Real.exp (2 * a / θ) * Real.exp (-d ^ 2)) ∨
      (∀ η : ℝ, 0 < η → ∃ ℓ e₁ e₂ : ℝ,
        0 ≤ ℓ ∧ 0 ≤ e₁ ∧ 0 ≤ e₂ ∧ ℓ < s + η ∧
          d ≤ ℓ + e₁ + e₂ + 2 * Real.sqrt (H * θ) ∧
          p ≤ 16 * Z ^ 2 / θ ^ n *
            Real.exp (2 * L - (e₁ ^ 2 + e₂ ^ 2) / (Q * θ)))) →
    p ≤ α * Z * Real.exp (-d ^ 2 / (8 + ε / 2)) := by
  let β := gaussianInterpolationParameter ε
  let θ := gaussianTimeParameter ε Q κ
  let D := 8 + ε / 2
  let a := (n : ℝ) / 2 + κ
  let H := Hn n
  let U := kernelBound n κ
  let B := U / θ ^ ((n : ℝ) / 2)
  let L := Real.sqrt (a / θ) * (Real.sqrt H + 10 * d)
  let T := 12 * B ^ 2 * Real.exp ((28 * a + H) / θ)
  let F := 2 * B * U * Real.exp (2 * a / θ)
  let Glog := interpolationLogBound n B a H θ β D
  let M₁ := U ^ 2 * Real.exp (H / D) / α
  let M₂ := 2 * T / α
  let M₃ := F / α
  let M₄ := Real.exp ((Glog - (1 + β) * Real.log α) / (1 - β))
  have hβs := gaussianInterpolationParameter_bounds hε
  have hθs := gaussianTimeParameter_bounds hε hQ hκ
  have hβ : 0 < β := hβs.1
  have hβ1 : β < 1 := by have hh : β ≤ 1 / 2 := hβs.2.1; linarith only [hh]
  have hθ : 0 < θ := hθs.1
  have hθ1 : θ < 1 := by have hh : θ ≤ 1 / 2 := hθs.2.1; linarith only [hh]
  have hD : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by dsimp [D]; linarith only [hε]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hH : 0 < H := Hn_pos n
  have hU : 0 < U := kernelBound_pos hn hκ
  have hB : 0 < B := div_pos hU (Real.rpow_pos_of_pos hθ _)
  have hT : 0 < T := by dsimp [T]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hthreshold : 1 + max M₁ (max M₂ (max M₃ M₄)) ≤ Z := hZ
  have hm₁ : M₁ < Z := by
    have hh := le_max_left M₁ (max M₂ (max M₃ M₄))
    linarith only [hthreshold, hh]
  have hm₂ : M₂ < Z := by
    have hh := (le_max_left M₂ (max M₃ M₄)).trans (le_max_right M₁ _)
    linarith only [hthreshold, hh]
  have hm₃ : M₃ < Z := by
    have hh := (le_max_left M₃ M₄).trans
      ((le_max_right M₂ (max M₃ M₄)).trans (le_max_right M₁ _))
    linarith only [hthreshold, hh]
  have hm₄ : M₄ < Z := by
    have hh := (le_max_right M₃ M₄).trans
      ((le_max_right M₂ (max M₃ M₄)).trans (le_max_right M₁ _))
    linarith only [hthreshold, hh]
  have hZpos : 0 < Z := (Real.exp_pos _).trans hm₄
  dsimp only
  intro hsplit htrial
  by_contra hfail
  have hlower : α * Z * Real.exp (-d ^ 2 / D) < p := lt_of_not_ge hfail
  have hpp : 0 < p := (mul_pos (mul_pos hα hZpos) (Real.exp_pos _)).trans hlower
  have hlarge : Real.sqrt H ≤ d := by
    by_contra hh
    have hdlt : d < Real.sqrt H := lt_of_not_ge hh
    have hdsq : d ^ 2 < H := by
      have hh' := (sq_lt_sq₀ hd (Real.sqrt_nonneg H)).mpr hdlt
      simpa only [Real.sq_sqrt hH.le] using hh'
    have hexp : Real.exp (-H / D) ≤ Real.exp (-d ^ 2 / D) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hdsq.le) hD.le)
    have hm : U ^ 2 * Real.exp (H / D) < α * Z := by
      have hh := (div_lt_iff₀ hα).mp hm₁
      simpa only [mul_comm] using hh
    have hmul := mul_lt_mul_of_pos_right hm (Real.exp_pos (-H / D))
    have hcancel : U ^ 2 * Real.exp (H / D) * Real.exp (-H / D) = U ^ 2 := by
      rw [mul_assoc, ← Real.exp_add, show H / D + -H / D = 0 by ring,
        Real.exp_zero, mul_one]
    rw [hcancel] at hmul
    have he := mul_le_mul_of_nonneg_left hexp (mul_pos hα hZpos).le
    have hh := hmul.trans_le he
    exact (not_lt_of_ge hp) (hh.trans hlower)
  have hexp : Real.exp (-d ^ 2) ≤ Real.exp (-d ^ 2 / D) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hD).mpr
    have hh := mul_le_mul_of_nonneg_left hD1 (sq_nonneg d)
    nlinarith only [hh]
  rcases htrial hlarge with hempty | happ
  · have hm : F < α * Z := by
      have hh := (div_lt_iff₀ hα).mp hm₃
      simpa only [mul_comm] using hh
    have hh := mul_lt_mul_of_pos_right hm (Real.exp_pos (-d ^ 2))
    have he := mul_le_mul_of_nonneg_left hexp (mul_pos hα hZpos).le
    exact (not_lt_of_ge (hempty.trans (hh.le.trans he))) hlower
  have herror : T * Real.exp (-d ^ 2) ≤ p / 2 := by
    have hm : 2 * T < α * Z := by
      have hh := (div_lt_iff₀ hα).mp hm₂
      simpa only [mul_comm] using hh
    have hh := mul_le_mul_of_nonneg_right hm.le (Real.exp_pos (-d ^ 2)).le
    have he := mul_le_mul_of_nonneg_left hexp (mul_pos hα hZpos).le
    have hb := hh.trans he
    nlinarith only [hb, hlower.le]
  have hfar := far_error_le (B := B) (d := d) ha hH.le hθ hθ1.le
  have hnear : p ≤ 8 * B ^ 2 * Real.exp (2 * L - s ^ 2 / (8 * (1 - θ))) := by
    have hh := hsplit hlarge
    change _ ≤ T * Real.exp (-d ^ 2) at hfar
    change p ≤ 4 * B ^ 2 * Real.exp (2 * L - s ^ 2 / (8 * (1 - θ))) + _ at hh
    nlinarith only [hh, hfar, herror]
  have hlog :
      (1 + β) * Real.log α + (1 - β) * Real.log Z ≤ Glog := by
    have hc : ContinuousAt
        (fun η : ℝ => Glog + ((s + η) ^ 2 - s ^ 2) / (8 * (1 - θ))) 0 := by
      fun_prop
    have ht : Tendsto
        (fun η : ℝ => Glog + ((s + η) ^ 2 - s ^ 2) / (8 * (1 - θ)))
        (𝓝[>] 0) (𝓝 Glog) := by
      simpa only [add_zero, sub_self, zero_div, add_zero] using
        hc.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [self_mem_nhdsWithin] with η hη
    obtain ⟨ℓ, e₁, e₂, hℓ, he₁, he₂, hℓs, htrans, htr⟩ := happ η hη
    have hh := log_interpolation_le hpp hB hZpos hα hβ hθ hθ1 hD hH.le ha
      hβs.2.2 hθs.2.2.1 hd hℓ he₁ he₂ htrans hlower.le hnear htr
    have hsq := (sq_le_sq₀ hℓ (add_nonneg hs hη.le)).mpr hℓs.le
    have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right hsq (s ^ 2))
      (show 0 ≤ 8 * (1 - θ) by positivity)
    exact hh.trans (add_le_add le_rfl hdiv)
  have hlast : (Glog - (1 + β) * Real.log α) / (1 - β) < Real.log Z :=
    (Real.lt_log_iff_exp_lt hZpos).mpr hm₄
  have hlast' := (div_lt_iff₀ (sub_pos.mpr hβ1)).mp hlast
  nlinarith only [hlog, hlast']

end RicciFlow.Bamler.HeatKernelBootstrap
