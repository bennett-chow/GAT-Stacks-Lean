/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ricci flow on a product of two surfaces: the scalar calculations

Source: DG Stacks, *Riemannian Geometry · Ricci Flow · Ricci flow on a product of surfaces*
(`riemannian-geometry/ricci-flow/products.html`).

Fix `0 ≤ s ≤ 1` and two closed surfaces of constant Gaussian curvatures `k₁ = 1 + s` and
`k₂ = 1 - s`. On the product, Ricci flow keeps the product form `g(t) = a₁(t) g₁ ⊕ a₂(t) g₂`.
In each block the Ricci tensor of `aᵢ gᵢ` is `(kᵢ / aᵢ)(aᵢ gᵢ) = kᵢ gᵢ`, so the flow equation
reduces to the scalar equation `aᵢ' = -2 kᵢ` with `aᵢ(0) = 1`. This file checks the scalar
consequences stated on the page.

* `scale_unique`: a continuous solution of `a' = -2k` on `[0, T)` with `a(0) = 1` is
  `a(t) = 1 - 2 k t`.
* `scales_pos_iff`: for `t ≥ 0` both coefficients `1 - 2(1 ± s)t` are positive exactly when
  `t < T = 1 / (2(1 + s))`, so `T` is the first time a coefficient vanishes.
* `scales_at_lifetime`, `lifetime_range`: at `T` the first coefficient is `0` and the second is
  `2s / (1 + s)`; and `1/4 ≤ T ≤ 1/2`.
* `curvature_blowup`: the Gaussian curvature `(1 + s) / a₁(t)` of the first factor tends to
  `+∞` as `t ↑ T`.
* `volume_formula`, `volume_hasDerivAt`, `volume_rate_hasDerivAt`: the volume ratio
  `V = a₁ a₂ = (1 - 2t)² - 4 s² t²` has `V' = -4 + 8(1 - s²) t` and `V'' = 8(1 - s²)`.
* `curvature_evolution`: with scalar curvature `R = 2k₁/a₁ + 2k₂/a₂` and
  `|Ric|² = 2(k₁/a₁)² + 2(k₂/a₂)²`, the page's equations `V' = -R V` and `R' = 2|Ric|²` hold
  wherever both coefficients are nonzero.
* `initial_rates`: `R(0) = 4`, `|Ric|²(0) = 4 + 4s²`, `R(0)² - 2|Ric|²(0) = 8(1 - s²)`, and the
  trace-free part `Ric - (R/4) g` has squared norm `4 s²` at time zero.
* `example_half`: the page's worked case `s = 1/2`, `t = 1/5`.

Not proved here: the geometric reduction (the Ricci tensor of a product, the Ricci tensor of a
constant multiple of a metric, uniqueness of Ricci flow on closed manifolds), and the distance
bounds `√a₂ D₂ ≤ d_t ≤ √a₂ D₂ + √a₁ D₁` with the resulting Gromov–Hausdorff limit.
-/

namespace RicciFlow.Geometry.RicciFlowExamples.ProductSurfaces

open Filter Topology

/-- A continuous solution of `a' = -2k` on `[0, T)` with `a(0) = 1` is the Ricci flow coefficient
  `a(t) = 1 - 2kt`. -/
theorem scale_unique (k T : ℝ) {a : ℝ → ℝ} (hcont : ContinuousOn a (Set.Ico 0 T))
    (ha : ∀ t ∈ Set.Ioo 0 T, HasDerivAt a (-2 * k) t) (h0 : a 0 = 1) :
    ∀ t ∈ Set.Ico 0 T, a t = 1 - 2 * k * t := by
  intro t ht
  rcases ht with ⟨ht0, htT⟩
  rcases ht0.eq_or_lt with h | h
  · subst h; simp [h0]
  · have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 htT⟩
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope a (fun _ => -2 * k) h (hcont.mono hsub)
      (fun x hx => ha x ⟨hx.1, lt_trans hx.2 htT⟩)
    rw [h0, sub_zero, eq_div_iff h.ne'] at hc'
    linarith

/-- For `t ≥ 0` both coefficients `aᵢ(t) = 1 - 2kᵢt`, `kᵢ = 1 ± s`, are positive exactly when
`t < T = 1/(2(1+s))`. -/
theorem scales_pos_iff {s t : ℝ} (hs0 : 0 ≤ s) (_hs1 : s ≤ 1) (ht : 0 ≤ t) :
    (0 < 1 - 2 * (1 + s) * t ∧ 0 < 1 - 2 * (1 - s) * t) ↔ t < 1 / (2 * (1 + s)) := by
  have hp : 0 < 2 * (1 + s) := by linarith
  rw [lt_div_iff₀ hp]
  constructor
  · rintro ⟨h1, -⟩; linarith
  · intro h
    refine ⟨by linarith, ?_⟩
    -- The page's range `s ≤ 1` is not needed: `1 - s ≤ 1 + s` follows from `0 ≤ s`.
    nlinarith

/-- At the lifetime `T = 1/(2(1+s))` the coefficients are `a₁(T) = 0` and `a₂(T) = 2s/(1+s)`. -/
theorem scales_at_lifetime {s : ℝ} (hs : 0 ≤ s) :
    1 - 2 * (1 + s) * (1 / (2 * (1 + s))) = 0 ∧
      1 - 2 * (1 - s) * (1 / (2 * (1 + s))) = 2 * s / (1 + s) := by
  have hp : (1 + s) ≠ 0 := by linarith
  constructor
  · field_simp; ring
  · field_simp; ring

/-- For `0 ≤ s ≤ 1` the lifetime `T = 1/(2(1+s))` of the product Ricci flow lies in `[1/4, 1/2]`. -/
theorem lifetime_range {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 / 4 ≤ 1 / (2 * (1 + s)) ∧ 1 / (2 * (1 + s)) ≤ 1 / 2 := by
  have hp : 0 < 2 * (1 + s) := by linarith
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_div_iff₀ hp (by norm_num)]; linarith

/-- The Gaussian curvature `k₁/a₁(t) = (1+s)/(1 - 2(1+s)t)` of the first factor tends to `+∞`
as `t ↑ T`. -/
theorem curvature_blowup {s : ℝ} (hs : 0 ≤ s) :
    Filter.Tendsto (fun t : ℝ => (1 + s) / (1 - 2 * (1 + s) * t))
      (nhdsWithin (1 / (2 * (1 + s))) (Set.Iio (1 / (2 * (1 + s))))) Filter.atTop := by
  have hc : 0 < 1 + s := by linarith
  have hd : Tendsto (fun t : ℝ => 1 - 2 * (1 + s) * t)
      (nhdsWithin (1 / (2 * (1 + s))) (Set.Iio (1 / (2 * (1 + s)))))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ => 1 - 2 * (1 + s) * t) := by fun_prop
      have h0 : 1 - 2 * (1 + s) * (1 / (2 * (1 + s))) = 0 := by field_simp; ring
      have := hcont.tendsto (1 / (2 * (1 + s)))
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hp : 0 < 2 * (1 + s) := by linarith
      have := (lt_div_iff₀ hp).1 ht
      simp only [Set.mem_Ioi]
      linarith
  have := (hd.inv_tendsto_nhdsGT_zero).const_mul_atTop hc
  simpa [div_eq_mul_inv] using this

/-- The volume ratio `V = a₁a₂` of the product Ricci flow equals `(1 - 2t)² - 4s²t²`. -/
theorem volume_formula (s t : ℝ) :
    (1 - 2 * (1 + s) * t) * (1 - 2 * (1 - s) * t) = (1 - 2 * t) ^ 2 - 4 * s ^ 2 * t ^ 2 := by
  ring

/-- The volume ratio `V = a₁a₂` has derivative `V' = -4 + 8(1 - s²)t`. -/
theorem volume_hasDerivAt (s t : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - 2 * (1 + s) * t) * (1 - 2 * (1 - s) * t))
      (-4 + 8 * (1 - s ^ 2) * t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * (1 + s) * t) (-(2 * (1 + s))) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * (1 + s))).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => 1 - 2 * (1 - s) * t) (-(2 * (1 - s))) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * (1 - s))).const_sub 1
  exact (h1.mul h2).congr_deriv (by ring)

/-- The volume rate `V' = -4 + 8(1 - s²)t` has derivative `V'' = 8(1 - s²)`. -/
theorem volume_rate_hasDerivAt (s t : ℝ) :
    HasDerivAt (fun t : ℝ => -4 + 8 * (1 - s ^ 2) * t) (8 * (1 - s ^ 2)) t := by
  simpa using ((hasDerivAt_id t).const_mul (8 * (1 - s ^ 2))).const_add (-4)

/-- Where `a₁, a₂ ≠ 0`, the volume `V = a₁a₂` satisfies `V' = -RV` and `R = 2k₁/a₁ + 2k₂/a₂`
  satisfies `R' = 2|Ric|²` with `|Ric|² = 2(k₁/a₁)² + 2(k₂/a₂)²`. -/
theorem curvature_evolution {s t : ℝ} (h₁ : 1 - 2 * (1 + s) * t ≠ 0)
    (h₂ : 1 - 2 * (1 - s) * t ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 - 2 * (1 + s) * t) * (1 - 2 * (1 - s) * t))
        (-(2 * (1 + s) / (1 - 2 * (1 + s) * t) + 2 * (1 - s) / (1 - 2 * (1 - s) * t)) *
          ((1 - 2 * (1 + s) * t) * (1 - 2 * (1 - s) * t))) t ∧
      HasDerivAt (fun t : ℝ => 2 * (1 + s) / (1 - 2 * (1 + s) * t) +
          2 * (1 - s) / (1 - 2 * (1 - s) * t))
        (2 * (2 * ((1 + s) / (1 - 2 * (1 + s) * t)) ^ 2 +
          2 * ((1 - s) / (1 - 2 * (1 - s) * t)) ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * (1 + s) * t) (-(2 * (1 + s))) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * (1 + s))).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => 1 - 2 * (1 - s) * t) (-(2 * (1 - s))) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * (1 - s))).const_sub 1
  constructor
  · refine (h1.mul h2).congr_deriv ?_
    field_simp
    ring
  · refine (((hasDerivAt_const t (2 * (1 + s))).div h1 h₁).add
      ((hasDerivAt_const t (2 * (1 - s))).div h2 h₂)).congr_deriv ?_
    field_simp
    ring

/-- At `t = 0`: `R = 4`, `|Ric|² = 4 + 4s²`, `R² - 2|Ric|² = 8(1 - s²)` and the trace-free Ricci
  tensor has squared norm `4s²`. -/
theorem initial_rates (s : ℝ) :
    2 * (1 + s) + 2 * (1 - s) = 4 ∧
      2 * (1 + s) ^ 2 + 2 * (1 - s) ^ 2 = 4 + 4 * s ^ 2 ∧
      (4 : ℝ) ^ 2 - 2 * (4 + 4 * s ^ 2) = 8 * (1 - s ^ 2) ∧
      2 * ((1 + s) - 4 / 4) ^ 2 + 2 * ((1 - s) - 4 / 4) ^ 2 = 4 * s ^ 2 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The worked case `s = 1/2`, `t = 1/5`: `T = 1/3`, `a₁ = 2/5`, `a₂ = 4/5`, `V = 8/25`,
`(1 - 2t)² = 9/25`. -/
theorem example_half :
    1 / (2 * (1 + (1 / 2 : ℝ))) = 1 / 3 ∧
      1 - 2 * (1 + (1 / 2 : ℝ)) * (1 / 5) = 2 / 5 ∧
      1 - 2 * (1 - (1 / 2 : ℝ)) * (1 / 5) = 4 / 5 ∧
      (2 / 5 : ℝ) * (4 / 5) = 8 / 25 ∧
      (1 - 2 * (1 : ℝ) * (1 / 5)) ^ 2 = 9 / 25 := by
  norm_num

end RicciFlow.Geometry.RicciFlowExamples.ProductSurfaces
