/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianQuantileCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Real analysis for the two-point metric flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.50
(arXiv 2008.09298v2: the unlabelled example after `Ex_not_Hausdorff`).

The example fixes `C > 0` with `16 A² ≤ C exp(A² / 16)` for all `A ≥ 0`, display (3.14).
`ConstantCondition C` is this condition; it is equivalent to `256 ≤ C e`
(`constantCondition_iff`), and `C = 100` is admissible.

The Gaussian law of the example reduces to a statement about two real numbers. Heat evolution
for elapsed time `τ` keeps the mean `m` of the two values of `u = Φ ∘ f` and multiplies their
half-difference `δ` by `exp(-C τ / D²)`. Writing `G(σ) = Φ⁻¹(m + e^{-Cσ/D²} δ) -
Φ⁻¹(m - e^{-Cσ/D²} δ)`, the function `D² / G(σ)² - σ` is nondecreasing
(`monotoneOn_sq_div_quantileGap_sub`). Its derivative is nonnegative exactly by the source's
inequality, here `cube_sub_le_mul_gaussianProfile_sub` in profile coordinates. The flow-facing
consequence is `abs_quantile_heat_sub_le`.

The printed proof of the source inequality bounds `(u + A)² - x²` on `[u, u + A/2]` from
below by `(u + A)² - (u - A/2)²`. The correct endpoint is `u + A/2`; the conclusion
`(A/2) exp(A²/16)` is unaffected. This file uses the corrected endpoint.
-/

open Set Filter Topology

noncomputable section

namespace Bamler.TwoPointFlow

/-! ## The constant condition (3.14) -/

/-- The source's constant condition (3.14): `16 A² ≤ C exp(A² / 16)` for every `A ≥ 0`. -/
def ConstantCondition (C : ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → 16 * A ^ 2 ≤ C * Real.exp (A ^ 2 / 16)

/-- The constant condition is equivalent to `256 ≤ C e`; the extremal choice is `A = 4`. -/
theorem constantCondition_iff {C : ℝ} : ConstantCondition C ↔ 256 ≤ C * Real.exp 1 := by
  constructor
  · intro h
    have := h 4 (by norm_num)
    norm_num at this
    linarith
  · intro h A hA
    have hC : 0 ≤ C := by
      by_contra hneg
      have : C * Real.exp 1 < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) (Real.exp_pos 1)
      linarith
    set x := A ^ 2 / 16 with hx
    have hx0 : 0 ≤ x := by positivity
    have hexp : x * Real.exp 1 ≤ Real.exp x := by
      have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
      calc x * Real.exp 1 ≤ Real.exp (x - 1) * Real.exp 1 :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
        _ = Real.exp x := by rw [← Real.exp_add]; ring_nf
    have h16 : 16 * A ^ 2 = 256 * x := by rw [hx]; ring
    rw [h16]
    calc 256 * x ≤ C * Real.exp 1 * x := mul_le_mul_of_nonneg_right h hx0
      _ = C * (x * Real.exp 1) := by ring
      _ ≤ C * Real.exp x := mul_le_mul_of_nonneg_left hexp hC

/-- Admissible constants are positive. -/
theorem ConstantCondition.pos {C : ℝ} (hC : ConstantCondition C) : 0 < C := by
  have h := constantCondition_iff.mp hC
  by_contra hneg
  have : C * Real.exp 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (Real.exp_pos 1).le
  linarith

/-- Larger constants remain admissible. -/
theorem ConstantCondition.mono {C C' : ℝ} (hC : ConstantCondition C) (hCC' : C ≤ C') :
    ConstantCondition C' :=
  constantCondition_iff.mpr ((constantCondition_iff.mp hC).trans
    (mul_le_mul_of_nonneg_right hCC' (Real.exp_pos 1).le))

/-- Every `C ≥ 95` is admissible, since `256 / e < 95`. -/
theorem constantCondition_of_le {C : ℝ} (hC : 95 ≤ C) : ConstantCondition C := by
  refine constantCondition_iff.mpr ?_
  have he := Real.exp_one_gt_d9
  nlinarith

/-- The constant `C = 100` is admissible. -/
theorem constantCondition_hundred : ConstantCondition 100 :=
  constantCondition_of_le (by norm_num)

/-! ## The source inequality -/

/-- The source inequality of Example 3.50 in profile coordinates: for `x ≤ y`,
`(y - x)³ ≤ C (Φ(y) - Φ(x)) (1/φ(x) + 1/φ(y))`. With `A = (y - x)/2` and `w = (x + y)/2` it is
the source's `(e^{(w-A)²/4} + e^{(w+A)²/4}) ∫_{w-A}^{w+A} e^{-s²/4} ds ≥ 8 A³ / C`. -/
theorem cube_sub_le_mul_gaussianProfile_sub {C : ℝ} (hC : ConstantCondition C) {x y : ℝ}
    (hxy : x ≤ y) :
    (y - x) ^ 3 ≤
      C * (gaussianProfile y - gaussianProfile x) *
        ((gaussianDensity x)⁻¹ + (gaussianDensity y)⁻¹) := by
  set A : ℝ := (y - x) / 2 with hA
  set w : ℝ := (x + y) / 2 with hw
  set R : ℝ := |w| + A / 2 with hR
  set P : ℝ := Real.sqrt (4 * Real.pi) with hP
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  have hP0 : 0 < P := by rw [hP]; positivity
  have hC0 : 0 < C := hC.pos
  have hxA : x = w - A := by rw [hw, hA]; ring
  have hyA : y = w + A := by rw [hw, hA]; ring
  -- a subinterval of length `A/2` inside `[x, y] ∩ [-R, R]`
  have hgap : P⁻¹ * Real.exp (-(R ^ 2) / 4) * (A / 2) ≤
      gaussianProfile y - gaussianProfile x := by
    rcases le_total 0 w with hw0 | hw0
    · have habs : |w| = w := abs_of_nonneg hw0
      have h := mul_sub_le_gaussianProfile_sub (R := R) (x := w) (y := w + A / 2)
        ⟨by rw [hR, habs]; linarith, by rw [hR, habs]; linarith⟩
        ⟨by rw [hR, habs]; linarith, by rw [hR, habs]⟩ (by linarith)
      have h1 : gaussianProfile (w + A / 2) ≤ gaussianProfile y :=
        strictMono_gaussianProfile.monotone (by rw [hyA]; linarith)
      have h2 : gaussianProfile x ≤ gaussianProfile w :=
        strictMono_gaussianProfile.monotone (by rw [hxA]; linarith)
      rw [show w + A / 2 - w = A / 2 by ring] at h
      linarith
    · have habs : |w| = -w := abs_of_nonpos hw0
      have h := mul_sub_le_gaussianProfile_sub (R := R) (x := w - A / 2) (y := w)
        ⟨by rw [hR, habs]; linarith, by rw [hR, habs]; linarith⟩
        ⟨by rw [hR, habs]; linarith, by rw [hR, habs]; linarith⟩ (by linarith)
      have h1 : gaussianProfile w ≤ gaussianProfile y :=
        strictMono_gaussianProfile.monotone (by rw [hyA]; linarith)
      have h2 : gaussianProfile x ≤ gaussianProfile (w - A / 2) :=
        strictMono_gaussianProfile.monotone (by rw [hxA]; linarith)
      rw [show w - (w - A / 2) = A / 2 by ring] at h
      linarith
  -- the reciprocal gaussianDensity at the endpoint farther from zero
  have hinv : P * Real.exp ((|w| + A) ^ 2 / 4) ≤ (gaussianDensity x)⁻¹ + (gaussianDensity y)⁻¹ := by
    rw [inv_gaussianDensity, inv_gaussianDensity, ← hP]
    have hx0 : 0 ≤ P * Real.exp (x ^ 2 / 4) := by positivity
    have hy0 : 0 ≤ P * Real.exp (y ^ 2 / 4) := by positivity
    rcases le_total 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0, ← hyA]
      linarith
    · have : (|w| + A) ^ 2 = x ^ 2 := by rw [abs_of_nonpos hw0, hxA]; ring
      rw [this]
      linarith
  have hexp : Real.exp (A ^ 2 / 16) ≤
      Real.exp (-(R ^ 2) / 4) * Real.exp ((|w| + A) ^ 2 / 4) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hR]
    nlinarith [abs_nonneg w]
  have hcond := hC A hA0
  have hgap0 : 0 ≤ gaussianProfile y - gaussianProfile x := by
    have := strictMono_gaussianProfile.monotone hxy
    linarith
  calc (y - x) ^ 3 = (A / 2) * (16 * A ^ 2) := by rw [hA]; ring
    _ ≤ (A / 2) * (C * Real.exp (A ^ 2 / 16)) := by gcongr
    _ ≤ (A / 2) * (C * (Real.exp (-(R ^ 2) / 4) * Real.exp ((|w| + A) ^ 2 / 4))) := by gcongr
    _ = C * (P⁻¹ * Real.exp (-(R ^ 2) / 4) * (A / 2)) *
          (P * Real.exp ((|w| + A) ^ 2 / 4)) := by
        field_simp
    _ ≤ C * (gaussianProfile y - gaussianProfile x) *
        ((gaussianDensity x)⁻¹ + (gaussianDensity y)⁻¹) := by
        gcongr

/-! ## Monotonicity of the normalized gap -/

/-- The profile-preimage gap after heat evolution for time `σ`, starting from mean `m` and
half-difference `δ` of the two profile values, with rate `C / D²`. -/
def quantileGap (C D m δ σ : ℝ) : ℝ :=
  gaussianQuantileReal (m + Real.exp (-(C / D ^ 2 * σ)) * δ) -
    gaussianQuantileReal (m - Real.exp (-(C / D ^ 2 * σ)) * δ)

section Gap

variable {C D m δ : ℝ}

private theorem mem_Ioo_of_nonneg (hC : 0 < C) (hδ : 0 < δ) (hlo : 0 < m - δ)
    (hhi : m + δ < 1) {σ : ℝ} (hσ : 0 ≤ σ) :
    m + Real.exp (-(C / D ^ 2 * σ)) * δ ∈ Ioo (0 : ℝ) 1 ∧
      m - Real.exp (-(C / D ^ 2 * σ)) * δ ∈ Ioo (0 : ℝ) 1 := by
  have he0 : 0 < Real.exp (-(C / D ^ 2 * σ)) := Real.exp_pos _
  have he1 : Real.exp (-(C / D ^ 2 * σ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h1 : Real.exp (-(C / D ^ 2 * σ)) * δ ≤ δ := by nlinarith
  have h2 : 0 < Real.exp (-(C / D ^ 2 * σ)) * δ := mul_pos he0 hδ
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem quantileGap_pos (hC : 0 < C) (hδ : 0 < δ) (hlo : 0 < m - δ)
    (hhi : m + δ < 1) {σ : ℝ} (hσ : 0 ≤ σ) : 0 < quantileGap C D m δ σ := by
  obtain ⟨hyp, hym⟩ := mem_Ioo_of_nonneg (D := D) hC hδ hlo hhi hσ
  have h2 : 0 < Real.exp (-(C / D ^ 2 * σ)) * δ := mul_pos (Real.exp_pos _) hδ
  exact sub_pos.mpr (strictMonoOn_gaussianQuantileReal hym hyp (by linarith))

private theorem hasDerivAt_quantileGap (hC : 0 < C) (hδ : 0 < δ) (hlo : 0 < m - δ)
    (hhi : m + δ < 1) {σ : ℝ} (hσ : 0 ≤ σ) :
    HasDerivAt (quantileGap C D m δ)
      (-(C / D ^ 2 * Real.exp (-(C / D ^ 2 * σ)) * δ) *
        ((gaussianDensity (gaussianQuantileReal (m + Real.exp (-(C / D ^ 2 * σ)) * δ)))⁻¹ +
          (gaussianDensity (gaussianQuantileReal (m - Real.exp (-(C / D ^ 2 * σ)) * δ)))⁻¹)) σ := by
  obtain ⟨hyp, hym⟩ := mem_Ioo_of_nonneg (D := D) hC hδ hlo hhi hσ
  have he : HasDerivAt (fun σ => Real.exp (-(C / D ^ 2 * σ)))
      (Real.exp (-(C / D ^ 2 * σ)) * (-(C / D ^ 2))) σ := by
    have := ((hasDerivAt_id σ).const_mul (C / D ^ 2)).neg.exp
    simpa using this
  have hp := (hasDerivAt_gaussianQuantileReal hyp).comp σ ((he.mul_const δ).const_add m)
  have hm := (hasDerivAt_gaussianQuantileReal hym).comp σ ((he.mul_const δ).const_sub m)
  exact (hp.sub hm).congr_deriv (by ring)

/-- The normalized gap `D² / G(σ)² - σ` is nondecreasing on `[0, ∞)`. Its derivative is
nonnegative by the source inequality `cube_sub_le_mul_gaussianProfile_sub`. -/
theorem monotoneOn_sq_div_quantileGap_sub (hC : ConstantCondition C) (hD : D ≠ 0)
    (hδ : 0 < δ) (hlo : 0 < m - δ) (hhi : m + δ < 1) :
    MonotoneOn (fun σ => D ^ 2 / quantileGap C D m δ σ ^ 2 - σ) (Ici 0) := by
  have hC0 := hC.pos
  have hD2 : 0 < D ^ 2 := by positivity
  set G := quantileGap C D m δ
  -- the derivative at every `σ ≥ 0`
  have hderiv : ∀ σ ∈ Ici (0 : ℝ), ∃ K', HasDerivAt (fun σ => D ^ 2 / G σ ^ 2 - σ) K' σ ∧
      0 ≤ K' := by
    intro σ hσ
    have hσ0 : 0 ≤ σ := hσ
    set e := Real.exp (-(C / D ^ 2 * σ)) with he
    set yp := m + e * δ
    set ym := m - e * δ
    obtain ⟨hyp, hym⟩ := mem_Ioo_of_nonneg (D := D) hC0 hδ hlo hhi hσ0
    set S := (gaussianDensity (gaussianQuantileReal yp))⁻¹ +
      (gaussianDensity (gaussianQuantileReal ym))⁻¹ with hS
    have hGd := hasDerivAt_quantileGap (D := D) hC0 hδ hlo hhi hσ0
    have hGpos : 0 < G σ := quantileGap_pos hC0 hδ hlo hhi hσ0
    set g := G σ with hg
    set g' := -(C / D ^ 2 * e * δ) * S with hg'
    have hsq : HasDerivAt (fun σ => G σ ^ 2) (2 * g * g') σ :=
      (hGd.pow 2).congr_deriv (by norm_num; exact Or.inl rfl)
    have hK := ((hsq.inv (pow_ne_zero 2 hGpos.ne')).const_mul (D ^ 2)).sub (hasDerivAt_id σ)
    refine ⟨D ^ 2 * (-(2 * g * g') / (g ^ 2) ^ 2) - 1, ?_, ?_⟩
    · have hfun : (fun σ => D ^ 2 / G σ ^ 2 - σ) =
          ((fun y => D ^ 2 * (fun σ => G σ ^ 2)⁻¹ y) - id) := by
        funext τ
        simp [div_eq_mul_inv]
      rw [hfun]
      exact hK
    · -- the source inequality at `x = Φ⁻¹(ym) ≤ y = Φ⁻¹(yp)`
      have hgdef : gaussianQuantileReal yp - gaussianQuantileReal ym = g := rfl
      have hkey := cube_sub_le_mul_gaussianProfile_sub hC
        (x := gaussianQuantileReal ym) (y := gaussianQuantileReal yp) (by linarith)
      rw [gaussianProfile_gaussianQuantileReal hyp,
        gaussianProfile_gaussianQuantileReal hym] at hkey
      rw [hgdef, add_comm ((gaussianDensity (gaussianQuantileReal ym))⁻¹), ← hS] at hkey
      have hS0 : 0 < S := by
        rw [hS]
        have := gaussianDensity_pos (gaussianQuantileReal yp)
        have := gaussianDensity_pos (gaussianQuantileReal ym)
        positivity
      have he0 : 0 < e := Real.exp_pos _
      have hyy : yp - ym = 2 * e * δ := by ring
      rw [hyy] at hkey
      -- `g³ ≤ 2 C e δ S` gives `1 ≤ 2 D² (C / D²) e δ S / g³`
      have hmain : g ^ 4 ≤ D ^ 2 * (2 * g * (C / D ^ 2 * e * δ * S)) := by
        have : D ^ 2 * (2 * g * (C / D ^ 2 * e * δ * S)) = g * (C * (2 * e * δ) * S) := by
          field_simp
        rw [this]
        nlinarith [pow_pos hGpos 3]
      have hg4 : 0 < (g ^ 2) ^ 2 := by positivity
      have hrw : D ^ 2 * (-(2 * g * g') / (g ^ 2) ^ 2) =
          D ^ 2 * (2 * g * (C / D ^ 2 * e * δ * S)) / (g ^ 2) ^ 2 := by
        rw [hg']
        ring
      rw [sub_nonneg, hrw, le_div_iff₀ hg4, one_mul]
      calc (g ^ 2) ^ 2 = g ^ 4 := by ring
        _ ≤ D ^ 2 * (2 * g * (C / D ^ 2 * e * δ * S)) := hmain
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨K', hK', -⟩ := hderiv σ hσ
    exact hK'.continuousAt.continuousWithinAt
  · intro σ hσ
    obtain ⟨K', hK', -⟩ := hderiv σ (interior_subset hσ)
    exact hK'.differentiableAt.differentiableWithinAt
  · intro σ hσ
    obtain ⟨K', hK', hK'0⟩ := hderiv σ (interior_subset hσ)
    rw [hK'.deriv]
    exact hK'0

end Gap

/-! ## The two-point heat step -/

/-- The weight that the backward kernel of Example 3.50 gives to the starting point after
elapsed time `τ`: `1/2 + 1/2 exp(-C τ / D²)`. -/
def weight (C D τ : ℝ) : ℝ := (1 + Real.exp (-(C * τ) / D ^ 2)) / 2

private theorem exp_neg_mul_div (C D τ : ℝ) :
    Real.exp (-(C * τ) / D ^ 2) = Real.exp (-(C / D ^ 2 * τ)) := by
  congr 1
  ring

theorem weight_zero (C D : ℝ) : weight C D 0 = 1 := by
  simp [weight]

theorem weight_le_one {C D τ : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) : weight C D τ ≤ 1 := by
  have : Real.exp (-(C * τ) / D ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hC hτ)) (sq_nonneg D))
  rw [weight]
  linarith

theorem weight_pos (C D τ : ℝ) : 0 < weight C D τ := by
  have := Real.exp_pos (-(C * τ) / D ^ 2)
  rw [weight]
  linarith

theorem half_lt_weight (C D τ : ℝ) : 1 / 2 < weight C D τ := by
  have := Real.exp_pos (-(C * τ) / D ^ 2)
  rw [weight]
  linarith

/-- The weights reproduce: `p(τ₁) p(τ₂) + (1 - p(τ₁))(1 - p(τ₂)) = p(τ₁ + τ₂)`, the source's
product identity for Property (7). -/
theorem weight_mul_add_one_sub_mul (C D τ₁ τ₂ : ℝ) :
    weight C D τ₁ * weight C D τ₂ + (1 - weight C D τ₁) * (1 - weight C D τ₂) =
      weight C D (τ₁ + τ₂) := by
  have h : Real.exp (-(C * (τ₁ + τ₂)) / D ^ 2) =
      Real.exp (-(C * τ₁) / D ^ 2) * Real.exp (-(C * τ₂) / D ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [weight, h]
  ring

/-- The off-diagonal weights reproduce. -/
theorem weight_mul_one_sub_add (C D τ₁ τ₂ : ℝ) :
    weight C D τ₁ * (1 - weight C D τ₂) + (1 - weight C D τ₁) * weight C D τ₂ =
      1 - weight C D (τ₁ + τ₂) := by
  have := weight_mul_add_one_sub_mul C D τ₁ τ₂
  linarith

/-- The two-point Gaussian step. If `|f₁ - f₂| ≤ D / √T`, then after heat evolution for time
`τ ≥ 0` the new profile preimages differ by at most `D / √(T + τ)`. -/
theorem abs_quantile_heat_sub_le {C D T τ : ℝ} (hC : ConstantCondition C) (hD : 0 < D)
    (hT : 0 < T) (hτ : 0 ≤ τ) {f₁ f₂ : ℝ} (hf : |f₁ - f₂| ≤ D / Real.sqrt T) :
    |gaussianQuantileReal (weight C D τ * gaussianProfile f₁ +
      (1 - weight C D τ) * gaussianProfile f₂) -
      gaussianQuantileReal (weight C D τ * gaussianProfile f₂ +
        (1 - weight C D τ) * gaussianProfile f₁)| ≤
      D / Real.sqrt (T + τ) := by
  wlog h21 : f₂ ≤ f₁ generalizing f₁ f₂
  · rw [abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge h21)
  have hC0 := hC.pos
  have hTτ : 0 < T + τ := by linarith
  have hRHS : 0 ≤ D / Real.sqrt (T + τ) := by positivity
  rcases eq_or_lt_of_le h21 with heq | hlt
  · rw [heq, sub_self, abs_zero]
    exact hRHS
  set u₁ := gaussianProfile f₁
  set u₂ := gaussianProfile f₂
  have hu : u₂ < u₁ := strictMono_gaussianProfile hlt
  set m := (u₁ + u₂) / 2 with hm
  set δ := (u₁ - u₂) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hlo : 0 < m - δ := by
    rw [hm, hδ]
    linarith [(gaussianProfile_mem_Ioo f₂).1]
  have hhi : m + δ < 1 := by
    rw [hm, hδ]
    linarith [(gaussianProfile_mem_Ioo f₁).2]
  have hargs₁ : weight C D τ * u₁ + (1 - weight C D τ) * u₂ =
      m + Real.exp (-(C / D ^ 2 * τ)) * δ := by
    rw [weight, exp_neg_mul_div, hm, hδ]
    ring
  have hargs₂ : weight C D τ * u₂ + (1 - weight C D τ) * u₁ =
      m - Real.exp (-(C / D ^ 2 * τ)) * δ := by
    rw [weight, exp_neg_mul_div, hm, hδ]
    ring
  rw [hargs₁, hargs₂]
  change |quantileGap C D m δ τ| ≤ _
  have hpos := quantileGap_pos (D := D) hC0 hδ0 hlo hhi hτ
  rw [abs_of_pos hpos]
  have hmono := monotoneOn_sq_div_quantileGap_sub hC hD.ne' hδ0 hlo hhi
    (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show τ ∈ Ici 0 from hτ) hτ
  have hG0 : quantileGap C D m δ 0 = f₁ - f₂ := by
    simp only [quantileGap, mul_zero, neg_zero, Real.exp_zero, one_mul]
    rw [show m + δ = u₁ by rw [hm, hδ]; ring, show m - δ = u₂ by rw [hm, hδ]; ring]
    simp [u₁, u₂]
  simp only [hG0, sub_zero] at hmono
  -- the initial bound `T ≤ D² / (f₁ - f₂)²`
  have hgap0 : 0 < f₁ - f₂ := sub_pos.mpr hlt
  have hinit : T ≤ D ^ 2 / (f₁ - f₂) ^ 2 := by
    have hsq : (f₁ - f₂) ^ 2 ≤ D ^ 2 / T := by
      have h1 : (f₁ - f₂) ^ 2 ≤ (D / Real.sqrt T) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hf 2
      rwa [div_pow, Real.sq_sqrt hT.le] at h1
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hT] at hsq
    linarith
  set g := quantileGap C D m δ τ
  have hfinal : T + τ ≤ D ^ 2 / g ^ 2 := by linarith
  have hg2 : g ^ 2 * (T + τ) ≤ D ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hfinal
    linarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hTτ)]
  have hsqrt : (g * Real.sqrt (T + τ)) ^ 2 ≤ D ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hTτ.le]
    exact hg2
  exact (pow_le_pow_iff_left₀ (by positivity) hD.le (by norm_num)).mp hsqrt

end Bamler.TwoPointFlow
