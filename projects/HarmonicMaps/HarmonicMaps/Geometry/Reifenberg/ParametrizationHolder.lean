/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.ParametrizationDistortion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic
import HarmonicMaps.Geometry.Reifenberg.SquashDistortion
import HarmonicMaps.Geometry.Reifenberg.StoppingRegularity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Holder estimates for the actual Euclidean parametrization

The original affine coordinates and actual-range homeomorphism are retained.
Both actual images lie in the unit ball; the diagonal and zero cutoff are
included. The Holder exponent assumption already implies the quadratic Dini
budget. The existing stopping-graph budget supplies the exponent condition,
without a new producer or tolerance cap.
Source: Chapter6 `c:reifenberg:actual_holder`, working book v60.
-/

section
/-
# Exact power bounds on the actual parametrization's image preimages

The Dini interval remains positive
for distinct images even at zero cutoff. The same affine seed coordinates and
actual-range homeomorphism are used throughout. This proves no rectifiability,
finite image measure or ambient flattening statement.
-/
open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace IsReifenbergSubspaceFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

private theorem integral_sq_coherenceError_div_le_log
    (hδ : (δ : ℝ) ≤ 1 / 4) {x : E} {A r R : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hr : 0 < r) (hcr : c x ≤ r) (hrR : r ≤ R) :
    (∫ s in Icc r R,
      (Reifenberg.coherenceError (ball 0 1) c L x s A).toReal ^ 2 / s) ≤
        16 * (δ : ℝ) ^ 2 * Real.log (R / r) := by
  have hi := hF.integrableOn_sq_coherenceError_div hδ hx hA hAmax hr hcr (R := R)
  have hinv : ContinuousOn (fun s : ℝ => s⁻¹) (Icc r R) :=
    continuousOn_inv₀.mono fun s hs => ne_of_gt (hr.trans_le hs.1)
  have hiupper : IntegrableOn (fun s : ℝ => 16 * (δ : ℝ) ^ 2 / s) (Icc r R) := by
    simpa only [IntegrableOn, div_eq_mul_inv] using
      hinv.integrableOn_Icc.const_mul (16 * (δ : ℝ) ^ 2)
  calc
    _ ≤ ∫ s in Icc r R, 16 * (δ : ℝ) ^ 2 / s := by
      apply setIntegral_mono_on hi hiupper measurableSet_Icc
      intro s hs
      have hs0 : 0 < s := hr.trans_le hs.1
      have he := hF.coherenceError_le hδ hx hs0 (hcr.trans hs.1) hA hAmax
      have he' : (Reifenberg.coherenceError (ball 0 1) c L x s A).toReal ≤
          4 * (δ : ℝ) := by
        have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
        simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] using hh
      have hsq : (Reifenberg.coherenceError (ball 0 1) c L x s A).toReal ^ 2 ≤
          16 * (δ : ℝ) ^ 2 := by
        nlinarith [ENNReal.toReal_nonneg
          (a := Reifenberg.coherenceError (ball 0 1) c L x s A)]
      exact div_le_div_of_nonneg_right hsq hs0.le
    _ = 16 * (δ : ℝ) ^ 2 * Real.log (R / r) := by
      simp_rw [div_eq_mul_inv]
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hrR, integral_inv_of_pos hr (hr.trans_le hrR),
        div_eq_mul_inv]

end IsReifenbergSubspaceFamily

private theorem power_bounds_of_dini_exp_bounds
    {C δ D p ell : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hell : 0 < ell)
    (hD : D ≤ 16 * δ ^ 2 * Real.log (2 / ell))
    (hb : Real.exp (-C * (δ + D)) * p ≤ ell ∧
      ell ≤ Real.exp (C * (δ + D)) * p) :
    let θ := 16 * C * δ ^ 2
    let H := C * δ + θ * Real.log 2
    ell ≤ Real.exp (H / (1 + θ)) * p ^ (1 / (1 + θ)) ∧
      p ≤ Real.exp H * ell ^ (1 - θ) := by
  let θ := 16 * C * δ ^ 2
  let H := C * δ + θ * Real.log 2
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθpos : 0 < 1 + θ := by positivity
  have hCD : C * D ≤ θ * (Real.log 2 - Real.log ell) := by
    have hh := mul_le_mul_of_nonneg_left hD hC
    rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hell.ne'] at hh
    dsimp only [θ]
    nlinarith only [hh]
  have hlo := Real.log_le_log (mul_pos (Real.exp_pos _) hp) hb.1
  rw [Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp] at hlo
  have hhi := Real.log_le_log hell hb.2
  rw [Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp] at hhi
  have hpLog : Real.log p ≤ H + (1 - θ) * Real.log ell := by
    dsimp only [H]
    nlinarith only [hlo, hCD]
  have hellLog : Real.log ell ≤ (H + Real.log p) / (1 + θ) := by
    apply (le_div_iff₀ hθpos).mpr
    dsimp only [H]
    nlinarith only [hhi, hCD]
  change ell ≤ Real.exp (H / (1 + θ)) * p ^ (1 / (1 + θ)) ∧
    p ≤ Real.exp H * ell ^ (1 - θ)
  constructor
  · calc
      ell ≤ Real.exp ((H + Real.log p) / (1 + θ)) :=
        (Real.log_le_iff_le_exp hell).mp hellLog
      _ = Real.exp (H / (1 + θ)) * p ^ (1 / (1 + θ)) := by
        rw [Real.rpow_def_of_pos hp, ← Real.exp_add]
        congr 1
        ring
  · calc
      p ≤ Real.exp (H + (1 - θ) * Real.log ell) :=
        (Real.log_le_iff_le_exp hp).mp hpLog
      _ = Real.exp H * ell ^ (1 - θ) := by
        rw [Real.rpow_def_of_pos hell, ← Real.exp_add]
        congr 1
        ring

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Exact forward and inverse Hölder powers on the full preimage of the
ambient unit ball. The zero-cutoff locus is included. The diagonal is handled
without interpreting the Dini integral at zero. -/
theorem dist_euclidean_parametrization_holder_bounds
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) :
    let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
      128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
    let θ := 16 * C * (δ : ℝ) ^ 2
    let H := C * (δ : ℝ) + θ * Real.log 2
    θ < 1 →
    let S := L 0 ((c 0 + 2) / 2)
    letI : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    ∀ (a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] S)
      (e : EuclideanSpace ℝ (Fin k) ≃ₜ range (d.limitMap hF)),
      (∀ u, (e u : E) = d.limitMap hF (a u)) →
      ∀ u v, (e u : E) ∈ ball (0 : E) 1 → (e v : E) ∈ ball (0 : E) 1 →
        dist (e u : E) (e v : E) ≤
            Real.exp (H / (1 + θ)) * (dist u v) ^ (1 / (1 + θ)) ∧
          dist u v ≤ Real.exp H * (dist (e u : E) (e v : E)) ^ (1 - θ) := by
  let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
    128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  let θ := 16 * C * (δ : ℝ) ^ 2
  let H := C * (δ : ℝ) + θ * Real.log 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
  let S := L 0 ((c 0 + 2) / 2)
  let : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  dsimp only
  intro hθ a e he u v hu hv
  change θ < 1 at hθ
  have hlogpos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlogupper : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith only [hh]
  have hS : (1 : ℝ) ≤ 8 ^ 10 / Real.log (3 / 2 : ℝ) := by
    apply (le_div_iff₀ hlogpos).mpr
    norm_num
    linarith only [hlogupper]
  have hKC : 128 * (squashDistortionBound M₁ M₂ : ℝ) ≤ C := by
    have hh := mul_le_mul_of_nonneg_left hS
      (by positivity : 0 ≤ 128 * (squashDistortionBound M₁ M₂ : ℝ))
    have hg : 0 ≤ 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) := by positivity
    dsimp only [C]
    linarith only [hh, hg]
  have hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1 := by
    have hKC' : 2 * (squashDistortionBound M₁ M₂ : ℝ) ≤ C := by
      nlinarith only [hKC, (squashDistortionBound M₁ M₂).coe_nonneg]
    have hh := mul_le_mul_of_nonneg_right hKC' (by positivity : 0 ≤ 16 * (δ : ℝ) ^ 2)
    have hR : 32 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2 ≤ 1 := by
      dsimp only [θ] at hθ
      nlinarith only [hh, hθ]
    exact_mod_cast hR
  change dist (e u : E) (e v : E) ≤
      Real.exp (H / (1 + θ)) * dist u v ^ (1 / (1 + θ)) ∧
    dist u v ≤ Real.exp H * dist (e u : E) (e v : E) ^ (1 - θ)
  by_cases huv : u = v
  · subst v
    have hforward : (0 : ℝ) < 1 / (1 + θ) := by positivity
    have hinverse : (0 : ℝ) < 1 - θ := by linarith only [hθ]
    simp only [dist_self, Real.zero_rpow hforward.ne', Real.zero_rpow hinverse.ne', mul_zero,
      le_refl, and_self]
  have hp : 0 < dist u v := dist_pos.mpr huv
  have hell : 0 < dist (e u : E) (e v : E) := by
    apply dist_pos.mpr
    intro hh
    exact huv (e.injective (Subtype.ext hh))
  let ell := dist (e u : E) (e v : E)
  let r := max ell (max (c (e u : E)) (c (e v : E)))
  have hellr : ell ≤ r := le_max_left _ _
  have hr : 0 < r := hell.trans_le hellr
  have hcr : c (e u : E) ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hell2 : ell < 2 := by
    have ht := dist_triangle (e u : E) 0 (e v : E)
    have hu' : dist (e u : E) 0 < 1 := hu
    have hv' : dist 0 (e v : E) < 1 := by simpa only [mem_ball, dist_comm] using hv
    change ell ≤ _ at ht
    linarith only [ht, hu', hv']
  have hr2 : r < 2 := max_lt hell2
    (max_lt (hF.cutoff_bounds (e u : E) hu).2 (hF.cutoff_bounds (e v : E) hv).2)
  have hG : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
    unfold graphBound
    calc
      1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
      _ ≤ _ := le_add_of_nonneg_right zero_le
  have hδ : (δ : ℝ) ≤ 1 / 4 := by
    have hd : δ ≤ graphBound M₁ M₂ * δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hG (show 0 ≤ δ from zero_le)
    have hd' : (δ : ℝ) ≤ ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) := by exact_mod_cast hd
    have hs' : ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) ≤ 1 / 100000 := by
      exact_mod_cast hsmall
    linarith only [hd', hs']
  have hD := hF.integral_sq_coherenceError_div_le_log hδ hu
    (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 13) le_rfl hr hcr hr2.le
  have hlog : Real.log (2 / r) ≤ Real.log (2 / ell) := by
    exact Real.log_le_log (div_pos (by norm_num) hr)
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hell hellr)
  have hD' := hD.trans (mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ 16 * (δ : ℝ) ^ 2))
  have hb := d.dist_euclidean_parametrization_exp_bounds hF hsmall hquad a e he u v hu hv huv
  exact power_bounds_of_dini_exp_bounds hC hp hell hD' hb

end Reifenberg.CutoffData
end
end

section
/-
# Existing stopping budgets imply the quadratic and Hölder budgets

No new cutoff, stopping constant or producer is
introduced. The constants below are the exact existing local graph, squash
distortion and two-transition expressions. All mechanics remain private.
-/
open scoped NNReal
noncomputable section

private theorem distortion_blocks_le_two_transition_sq
    {C D M : ℝ} (hC : 128 ≤ C) (hD : 0 ≤ D) (hM : 2000 * D ≤ M) :
    let H := 1024 + 32 * C + 2 * D * (2048 + 32 * C)
    let N := 2 * C + 32 + 4 * D * (32 + C)
    let B₀ := 32 * (C + 1)
    let F := fun B => (8 + 16 * M) * B + 24 * (4 * (1 + 3 * M)) + 4
    2000 * (2 * H + H ^ 2 + C ^ 2 + N ^ 2) ≤ (F (F B₀)) ^ 2 := by
  let H := 1024 + 32 * C + 2 * D * (2048 + 32 * C)
  let N := 2 * C + 32 + 4 * D * (32 + C)
  let a := 8 + 16 * M
  let b := 24 * (4 * (1 + 3 * M)) + 4
  let B := a * (a * (32 * (C + 1)) + b) + b
  let U := C * (1 + 3 * D)
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hM0 : 0 ≤ M := (mul_nonneg (by norm_num) hD).trans hM
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hU : 128 ≤ U := by
    dsimp only [U]
    nlinarith only [hC, mul_nonneg hC0 hD]
  have hU0 : 0 ≤ U := by linarith only [hU]
  have hH0 : 0 ≤ H := by dsimp only [H]; positivity
  have hN0 : 0 ≤ N := by dsimp only [N]; positivity
  have hH : H ≤ 40 * U := by
    dsimp only [H, U]
    nlinarith only [hC, hD, mul_nonneg hD (sub_nonneg.mpr hC)]
  have hN : N ≤ 3 * U := by
    dsimp only [N, U]
    nlinarith only [hC, hD, mul_nonneg hD (sub_nonneg.mpr hC)]
  have hCU : C ≤ U := by
    dsimp only [U]
    nlinarith only [mul_nonneg hC0 hD]
  have hHsq : H ^ 2 ≤ 1600 * U ^ 2 := by
    have hh := mul_self_le_mul_self hH0 hH
    nlinarith only [hh]
  have hNsq : N ^ 2 ≤ 9 * U ^ 2 := by
    have hh := mul_self_le_mul_self hN0 hN
    nlinarith only [hh]
  have hCsq : C ^ 2 ≤ U ^ 2 := by
    have hh := mul_self_le_mul_self hC0 hCU
    nlinarith only [hh]
  have hlinear : 2 * H ≤ U ^ 2 := by
    have hh : 0 ≤ U * (U - 80) := mul_nonneg hU0 (by linarith only [hU])
    nlinarith only [hH, hh]
  have hK : 2 * H + H ^ 2 + C ^ 2 + N ^ 2 ≤ 1611 * U ^ 2 := by
    linarith only [hHsq, hNsq, hCsq, hlinear]
  have hasq : 64 * (1 + 3 * D) ≤ a ^ 2 := by
    dsimp only [a]
    nlinarith only [hM, hD, sq_nonneg M]
  have hB : 2048 * U ≤ B := by
    calc
      2048 * U = 32 * C * (64 * (1 + 3 * D)) := by dsimp only [U]; ring
      _ ≤ 32 * C * a ^ 2 := mul_le_mul_of_nonneg_left hasq (by positivity)
      _ = a * (a * (32 * C)) := by ring
      _ ≤ a * (a * (32 * (C + 1))) := by gcongr; linarith
      _ ≤ B := by dsimp only [B]; nlinarith only [hb, mul_nonneg ha hb]
  have hBsq : (2048 * U) ^ 2 ≤ B ^ 2 := by
    have hh := mul_self_le_mul_self (by positivity : 0 ≤ 2048 * U) hB
    nlinarith only [hh]
  have hfinal : 2000 * (2 * H + H ^ 2 + C ^ 2 + N ^ 2) ≤ B ^ 2 := by
    nlinarith only [hK, hBsq, sq_nonneg U]
  dsimp only
  convert hfinal using 1
  dsimp only [H, N, B, a, b]
  ring

private theorem quadratic_and_holder_of_two_scalar_budgets
    {G K B δ : ℝ} (hG : 1 ≤ G) (hK : 0 ≤ K) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hcompare : 2000 * K ≤ B ^ 2)
    (hsmall : G * δ ≤ 1 / 100000) (hreg : B * δ ≤ 1 / 100000) :
    32 * K * δ ^ 2 ≤ 1 ∧
      16 * (400 * G / (1 - (1 / 1000 : ℝ)) +
        128 * K * (8 ^ 10 / Real.log (3 / 2 : ℝ))) * δ ^ 2 < 1 / 2 := by
  have hδsmall : δ ≤ 1 / 100000 := by
    have hh := mul_le_mul_of_nonneg_right hG hδ
    nlinarith only [hh, hsmall]
  have hGsq : G * δ ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by
    have hh := mul_le_mul hsmall hδsmall hδ (by norm_num : (0 : ℝ) ≤ 1 / 100000)
    nlinarith only [hh]
  have hBsq : B ^ 2 * δ ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by
    have hh := mul_self_le_mul_self (mul_nonneg hB hδ) hreg
    nlinarith only [hh]
  have hKsq : K * δ ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 / 2000 := by
    have hh := mul_le_mul_of_nonneg_right hcompare (sq_nonneg δ)
    nlinarith only [hh, hBsq]
  have hlog : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    simpa only [show (1 : ℝ) - (3 / 2)⁻¹ = 1 / 3 by norm_num] using
      Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hlogpos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hS : (8 : ℝ) ^ 10 / Real.log (3 / 2 : ℝ) ≤ 3 * (8 : ℝ) ^ 10 := by
    apply (div_le_iff₀ hlogpos).mpr
    nlinarith only [hlog]
  have hSK : (8 ^ 10 / Real.log (3 / 2 : ℝ)) * (K * δ ^ 2) ≤
      (3 * (8 : ℝ) ^ 10) * ((1 / 100000 : ℝ) ^ 2 / 2000) :=
    mul_le_mul hS hKsq (mul_nonneg hK (sq_nonneg δ)) (by norm_num)
  constructor
  · nlinarith only [hKsq]
  · have hGterm := mul_le_mul_of_nonneg_left hGsq
      (by norm_num : (0 : ℝ) ≤ 6400 / (1 - (1 / 1000 : ℝ)))
    norm_num at hGterm hSK ⊢
    nlinarith only [hGterm, hSK]

namespace Reifenberg

theorem holder_exponent_lt_half_of_stopping_graph_bound
    (M₁ M₂ δ : ℝ≥0)
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      ((B₂ * δ : ℝ≥0) : ℝ) ≤ 1 / 100000) :
    16 * (400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
        128 * (squashDistortionBound M₁ M₂ : ℝ) *
          (8 ^ 10 / Real.log (3 / 2 : ℝ))) * (δ : ℝ) ^ 2 < 1 / 2 := by
  let C : ℝ := localGraphBound M₁ M₂
  let D : ℝ := 1000 * (M₁ : ℝ)
  let M : ℝ := 2000000 * (M₁ : ℝ) + 4000000000000 * (M₂ : ℝ)
  let F : ℝ → ℝ := fun B => (8 + 16 * M) * B + 24 * (4 * (1 + 3 * M)) + 4
  let B := F (F (32 * (C + 1)))
  have hC : 128 ≤ C := by
    dsimp only [C, localGraphBound]
    exact_mod_cast (le_add_of_nonneg_right
      (show (0 : ℝ≥0) ≤ (256 * (1 + 3 * (2000 * M₁ + 4000000 * M₂))) / 1000
        from zero_le))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hM : 2000 * D ≤ M := by
    dsimp only [D, M]
    nlinarith only [M₂.coe_nonneg]
  have hcompare : 2000 * (squashDistortionBound M₁ M₂ : ℝ) ≤ B ^ 2 := by
    have hh := distortion_blocks_le_two_transition_sq hC hD hM
    simpa only [squashDistortionBound, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_pow, NNReal.coe_ofNat, C, D, M, F, B] using hh
  have hG : (1 : ℝ) ≤ (graphBound M₁ M₂ : ℝ) := by
    have hh : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
      unfold graphBound
      calc
        1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
        _ ≤ _ := le_add_of_nonneg_right zero_le
    exact_mod_cast hh
  have hB : 0 ≤ B := by dsimp only [B, F, M, C]; positivity
  have hreg' : B * (δ : ℝ) ≤ 1 / 100000 := by
    dsimp only at hreg
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_one, B, F, M, C] using hreg
  have hGB : (graphBound M₁ M₂ : ℝ) ≤ B := by
    have hh := CutoffData.graphBound_le_two_stopping_steps M₁ M₂
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_one, B, F, M, C] using (NNReal.coe_le_coe.mpr hh)
  have hsmall' : (graphBound M₁ M₂ : ℝ) * (δ : ℝ) ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right hGB δ.coe_nonneg).trans hreg'
  obtain ⟨_hquad, hholder⟩ := quadratic_and_holder_of_two_scalar_budgets
    hG (squashDistortionBound M₁ M₂).coe_nonneg hB δ.coe_nonneg hcompare hsmall' hreg'
  exact hholder

end Reifenberg
end
end

open scoped NNReal
noncomputable section
namespace Reifenberg

/-- The actual two-transition stopping budget implies the quadratic budget
required by the actual paired-trajectory distortion theorem. -/
theorem quadratic_budget_of_stopping_graph_bound
    (M₁ M₂ δ : ℝ≥0)
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      B₂ * δ ≤ 1 / 100000) :
    32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1 := by
  have hholder := holder_exponent_lt_half_of_stopping_graph_bound M₁ M₂ δ
    (by exact_mod_cast hreg)
  let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
    128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  have hlogpos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlogupper : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith only [h]
  have hS : (1 : ℝ) ≤ 8 ^ 10 / Real.log (3 / 2 : ℝ) := by
    apply (le_div_iff₀ hlogpos).mpr
    norm_num
    linarith only [hlogupper]
  have hKC : 2 * (squashDistortionBound M₁ M₂ : ℝ) ≤ C := by
    have h := mul_le_mul_of_nonneg_left hS
      (by positivity : 0 ≤ 128 * (squashDistortionBound M₁ M₂ : ℝ))
    have hg : 0 ≤ 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) :=
      by positivity
    dsimp only [C]
    nlinarith only [h, hg, (squashDistortionBound M₁ M₂).coe_nonneg]
  have h := mul_le_mul_of_nonneg_right hKC (by positivity : 0 ≤ 16 * (δ : ℝ) ^ 2)
  change 16 * C * (δ : ℝ) ^ 2 < 1 / 2 at hholder
  have hreal : 32 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2 ≤ 1 := by
    nlinarith only [h, hholder]
  exact_mod_cast hreal

end Reifenberg
end
