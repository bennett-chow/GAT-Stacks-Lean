/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Theorem 15.69, (L-tube): the measure theory, and why the frozen statement needs measurability

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof of (15.71) on the limit
(research note `the project notes`, §2 (L-tube)); child (L-tube)
`Thm1569LimitDefectTubeStatement` of `Thm1569LimitDefectMassSplit.lean` (J753).

## The two Fatou steps, generically

(L-tube) lets first `r → 0` (`η_r → 1` on the slice), then `L → ∞` (`φ_L → 1`), in the bound
`m(φ_L η_r) ≤ C(L) r⁻³ |tube(2r)| + Cf / L`, where
`m(ψ) = ∫⁻ ofReal(|Λ| K ψ) dg_{s₁}` is a *lower* integral. The integrand `|Λ| K` need not be
measurable; this costs nothing, because a lower integral equals the integral of a measurable
minorant (`exists_measurable_le_lintegral_eq`). The *varying* factors must be measurable:

* `lintegral_le_of_mul_tendsto_one`: `G` arbitrary, `a_k` measurable with `a_k → 1` pointwise,
  `∫⁻ G a_k ≤ b_k` eventually and `b_k → B`, then `∫⁻ G ≤ B` (Fatou with a fixed non-measurable
  factor);
* `lintegral_eq_zero_of_two_cutoff_bounds`: the two steps together: `∫⁻ G = 0` from
  `∫⁻ G a_L e_k ≤ t_{L,k} + c_L`, `t_{L,·} → 0`, `c_L → 0`, `a_L, e_k` measurable, `→ 1`.

## Why `Thm1569LimitDefectTubeStatement` is not provable as frozen (REVISE, J766)

`Thm1569LimitDefectKatoBound` gives far cutoffs `φL : ℕ → SpaceTime → ℝ` with values in
`[0, 1]` and `φL L → 1` on `ℛ_{<0}`, but **no measurability**. Then the `L → ∞` step fails:
monotone convergence and Fatou are false for lower integrals of non-measurable functions. Take a
Lusin–Sierpiński partition `c₁.Carrier = ⋃ᵢ Vᵢ` into sets of full outer measure,
`U_L = V₀ ∪ … ∪ V_L` (inner measure `0`, increasing, union everything), and
`φL L (c₁(q, s₁)) = 1_{U_L}(q)` (`1` off the slice). Then every `m(φL L · η_r) = 0`, so the Kato
bound holds with `Cf = 0`, `φL L → 1` everywhere, yet the chart mass `∫⁻ ofReal(|Λ| K)` is
positive whenever `|Λ| K > 0` on a set of positive measure. The Tube statement does not bind
`Thm1569IsTransport`, so `v`, `Wt` are arbitrary: e.g. `v = 0`, `Wt h = (h - s₀) w` with a
bump `w ≥ 0`, `w ≢ 0`, gives `Λ(q) = τ₀ ∫ w K(c₁(q, s₁); c₀(·, s₀)) > 0`. Hence the frozen
statement is false in every setting that admits a `Δ = 4` cutoff (`Thm1560IsLimitCutoff`) and a
chart with positive slice volume (if no such cutoff exists, (L-bd) is false instead).

Fix: add `∀ L, Measurable (φL L)` (or continuity; the intended `φ_L = η ∘ w_L` is smooth) to
`Thm1569LimitDefectKatoBound`. The `r → 0` step needs `q ↦ η_r(c₁(q, s₁))` measurable, which is
derivable: `c₁.toRegularPartChart` is in the atlas of `thm1560Spacetime` and (b3)
(`IsSmoothWithGradientTimeBounds`) gives local smooth extensions there. With these, (L-tube) is
`lintegral_eq_zero_of_two_cutoff_bounds` with `G = ofReal(|Λ| K)`, `a_L = ofReal(φL L ∘ c₁)`,
`e_k = ofReal(η_{r_k} ∘ c₁)`, `r_k → 0`, and (a) at `ε = 1/2` for `t_{L,k}`.
-/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace RicciFlow.Bamler.Structure

variable {α : Type*} [MeasurableSpace α]

/-- **Fatou with a fixed non-measurable factor.** For an arbitrary `G : α → ℝ≥0∞` and measurable
`a_k → 1` pointwise: if `∫⁻ G a_k ≤ b_k` eventually and `b_k → B`, then `∫⁻ G ≤ B`. The lower
integral of `G` is that of a measurable minorant `G' ≤ G`, and Fatou applies to `G' a_k`. -/
theorem lintegral_le_of_mul_tendsto_one (μ : Measure α) (G : α → ℝ≥0∞)
    (a : ℕ → α → ℝ≥0∞) (ha : ∀ k, Measurable (a k))
    (h1 : ∀ x, Tendsto (fun k => a k x) atTop (𝓝 1)) (b : ℕ → ℝ≥0∞) (B : ℝ≥0∞)
    (hb : ∀ᶠ k in atTop, ∫⁻ x, G x * a k x ∂μ ≤ b k) (hB : Tendsto b atTop (𝓝 B)) :
    ∫⁻ x, G x ∂μ ≤ B := by
  obtain ⟨G', hG'm, hG'le, hG'eq⟩ := exists_measurable_le_lintegral_eq μ G
  rw [hG'eq]
  have hlim : ∀ x, liminf (fun k => G' x * a k x) atTop = G' x := by
    intro x
    have h := ENNReal.Tendsto.const_mul (a := G' x) (h1 x) (Or.inl one_ne_zero)
    rw [mul_one] at h
    exact h.liminf_eq
  calc ∫⁻ x, G' x ∂μ = ∫⁻ x, liminf (fun k => G' x * a k x) atTop ∂μ := by simp_rw [hlim]
    _ ≤ liminf (fun k => ∫⁻ x, G' x * a k x ∂μ) atTop :=
        lintegral_liminf_le fun k => hG'm.mul (ha k)
    _ ≤ liminf b atTop := by
        refine liminf_le_liminf ?_
        filter_upwards [hb] with k hk
        refine le_trans (lintegral_mono fun x => ?_) hk
        gcongr
        exact hG'le x
    _ = B := hB.liminf_eq

/-- **The two cutoff limits of (L-tube), generically.** `G` arbitrary; far cutoffs `a_L` and
near cutoffs `e_k`, measurable, tending to `1` pointwise; if for all large `L`, eventually in `k`,
`∫⁻ G a_L e_k ≤ t_{L,k} + c_L` with `t_{L,k} → 0` (`k → ∞`) and `c_L → 0`, then `∫⁻ G = 0`. -/
theorem lintegral_eq_zero_of_two_cutoff_bounds (μ : Measure α) (G : α → ℝ≥0∞)
    (a e : ℕ → α → ℝ≥0∞) (ha : ∀ L, Measurable (a L)) (he : ∀ k, Measurable (e k))
    (ha1 : ∀ x, Tendsto (fun L => a L x) atTop (𝓝 1))
    (he1 : ∀ x, Tendsto (fun k => e k x) atTop (𝓝 1))
    (t : ℕ → ℕ → ℝ≥0∞) (c : ℕ → ℝ≥0∞)
    (ht : ∀ᶠ L in atTop, Tendsto (t L) atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0))
    (hbd : ∀ᶠ L in atTop, ∀ᶠ k in atTop, ∫⁻ x, G x * a L x * e k x ∂μ ≤ t L k + c L) :
    ∫⁻ x, G x ∂μ = 0 := by
  have hstep : ∀ᶠ L in atTop, ∫⁻ x, G x * a L x ∂μ ≤ c L := by
    filter_upwards [ht, hbd] with L htL hL
    have hlim : Tendsto (fun k => t L k + c L) atTop (𝓝 (0 + c L)) :=
      htL.add tendsto_const_nhds
    rw [zero_add] at hlim
    exact lintegral_le_of_mul_tendsto_one μ (fun x => G x * a L x) e he he1 _ _ hL hlim
  exact le_antisymm (lintegral_le_of_mul_tendsto_one μ G a ha ha1 c 0 hstep hc) zero_le

end RicciFlow.Bamler.Structure
