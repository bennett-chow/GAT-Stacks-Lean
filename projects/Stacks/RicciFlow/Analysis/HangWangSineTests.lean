/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-! # One-variable steps of the two-point proof of Hang–Wang rigidity

Source: Differential Geometry Stacks Project, Geometric Analysis, *Harmonic Functions,
Eigenvalues and Heat*, "A two-point proof of circle rigidity"
(`geometric-analysis/harmonic-functions/pairs.html`, items `#proof`, `#test`, `#wave`, `#rise`,
`#ends`, `#unique`). The theorem there (Hang–Wang) says that a closed connected manifold with
`Ric ≥ 0`, diameter `D` and first eigenvalue `λ₁ = π² / D²` is a circle of circumference `2D`.

The proof compares the rise `A = u(y) - u(x)` of a first eigenfunction `u` (normalized so that
`Δu = -u` and `max u - min u = 2`) with `2 φ(s)`, where `s = d(x, y) / 2` is half the distance.
This file proves only the real-variable facts that argument uses. Nothing about manifolds,
distance functions, Hessians or eigenfunctions is formalized here (not proved here); those
geometric inputs enter the page's argument as the numbers `φ`, `φ₂`, `F`, `dᵢ` below.

* `#proof`: with `c = π / D` and `λ₁ = π² / D²`, `c⁻² λ₁ = 1` (`rescaled_eigenvalue_eq_one`).
* `#test`: the contact inequality `-2 φ ≤ 2 φ₂` (with `φ₂` standing for `φ''(s)`) is equivalent
  to `0 ≤ φ₂ + φ`, so `φ'' + φ < 0` rules out contact (`contact_test_iff`,
  `not_contact_of_wave_neg`).
* `#wave`, proof of the bound in `#rise`: the perturbed sine `ψ_ε(s) = sin((1 + ε) s + ε)` has
  `ψ_ε'' + ψ_ε = -((1 + ε)² - 1) ψ_ε`, which is negative where `ψ_ε > 0` and `ε > 0`;
  for `ε > 0` it is positive for `0 ≤ s ≤ (π/2 - ε)/(1 + ε)` and strictly increasing
  (positive derivative) for `0 ≤ s < (π/2 - ε)/(1 + ε)`.
* `#wave`, proof that equality in `#rise` is attained ("no deficit"): the tilted sine
  `ψ(s) = (1 + η) sin s - δ cos s - η` has `ψ(π/2) = 1`,
  `ψ'(π/2) = δ` and `ψ'' + ψ = -η`. It satisfies `ψ(a) > 0` once `η, δ ≥ 0` and
  `η + δ < sin a`, and if `0 ≤ a`, `η ≥ 0`, `δ > 0`, `ψ(a) > 0`, then `ψ > 0` and `ψ' > 0`
  on `[a, π/2]`.
* `#ends`: `g(h) = 2 cos h` has `g(0) = 2`, `g'(0) = 0`, `g''(0) = -2`; a function `F` with
  `F(0) = 2`, `F'(0) = 0`, second derivative `F₂` at `0`, and `F(h) ≤ 2 cos h` for small `h > 0`
  has `F₂ ≤ -2` (`second_deriv_le_of_le_two_cos`). On the page `F(h)` is
  `u(γ(π - h)) - u(γ(h))` and `F₂ = H_q(T,T) - H_p(T,T)`. The trace step: numbers `d₀, …, dₙ`
  with sum `-2`, `d₀ ≤ -2` and `dᵢ ≤ 0` for `i ≥ 1` satisfy `d₀ = -2` and `dᵢ = 0` for `i ≥ 1`.
* `#unique`: on `(0, π/2)` the cosine takes values in `(0, 1)` and is injective, so the length
  `cos s` of `∇u(x)` determines `s`. The geometric consequence (`∇u(x) = cos s T` and the
  uniqueness of the partner `exp_x(2sT)`) is not proved here.
-/

namespace RicciFlow.Analysis.HangWangSineTests

/-! ### Rescaling and the contact test (`#proof`, `#test`) -/

/-- Rescaling to diameter `π` (`#proof`). Multiplying lengths by `c = π / D` replaces the metric
`g` by `c² g`; the Laplacian becomes `c⁻² Δ`, so the eigenvalue `λ₁ = π² / D²` becomes
`c⁻² λ₁ = 1`. This is the real identity `(π / D)⁻¹ ^ 2 * (π² / D²) = 1`; `D > 0` is used only
to divide by `D`. -/
theorem rescaled_eigenvalue_eq_one {D : ℝ} (hD : 0 < D) :
    (Real.pi / D)⁻¹ ^ 2 * (Real.pi ^ 2 / D ^ 2) = 1 := by
  rw [inv_div, div_pow, div_mul_div_comm, mul_comm (D ^ 2) (Real.pi ^ 2)]
  exact div_self (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 2 hD.ne'))

/-- The contact test (`#test`). At a contact pair the two motions give
`-2 φ(s) = Δu(y) - Δu(x) ≤ 2 φ''(s)`; here `φ` stands for the value `φ(s)` and `φ₂` for
`φ''(s)`. The inequality holds exactly when `φ'' + φ ≥ 0` at `s`. -/
theorem contact_test_iff (φ φ₂ : ℝ) : -2 * φ ≤ 2 * φ₂ ↔ 0 ≤ φ₂ + φ := by
  constructor <;> intro h <;> linarith

/-- A strict wave inequality rules out contact (`#test`): if `φ''(s) + φ(s) < 0` then the
contact inequality `-2 φ(s) ≤ 2 φ''(s)` fails. -/
theorem not_contact_of_wave_neg {φ φ₂ : ℝ} (h : φ₂ + φ < 0) : ¬-2 * φ ≤ 2 * φ₂ := by
  intro h'
  linarith

/-! ### The perturbed sine (`#wave`) -/

/-- The perturbed sine `ψ_ε(s) = sin((1 + ε) s + ε)` of `#wave`. For `ε > 0` it bends a little
faster than `sin s`, and its graph is shifted left by `ε / (1 + ε)`. -/
noncomputable def perturbedSine (ε s : ℝ) : ℝ := Real.sin ((1 + ε) * s + ε)

/-- First derivative of the perturbed sine: `ψ_ε'(s) = (1 + ε) cos((1 + ε) s + ε)`. -/
theorem hasDerivAt_perturbedSine (ε s : ℝ) :
    HasDerivAt (perturbedSine ε) ((1 + ε) * Real.cos ((1 + ε) * s + ε)) s := by
  have h1 : HasDerivAt (fun t : ℝ => (1 + ε) * t + ε) (1 + ε) s := by
    simpa using ((hasDerivAt_id' s).const_mul (1 + ε)).add_const ε
  change HasDerivAt (fun t : ℝ => Real.sin ((1 + ε) * t + ε)) _ s
  convert h1.sin using 1
  ring

/-- Second derivative of the perturbed sine: `ψ_ε''(s) = -(1 + ε)² ψ_ε(s)` for every real `s`
and `ε`. -/
theorem deriv_deriv_perturbedSine (ε s : ℝ) :
    deriv (deriv (perturbedSine ε)) s = -(1 + ε) ^ 2 * perturbedSine ε s := by
  have hd : deriv (perturbedSine ε) = fun t => (1 + ε) * Real.cos ((1 + ε) * t + ε) :=
    funext fun t => (hasDerivAt_perturbedSine ε t).deriv
  have h1 : HasDerivAt (fun t : ℝ => (1 + ε) * t + ε) (1 + ε) s := by
    simpa using ((hasDerivAt_id' s).const_mul (1 + ε)).add_const ε
  rw [hd, ((h1.cos).const_mul (1 + ε)).deriv]
  change _ = -(1 + ε) ^ 2 * Real.sin ((1 + ε) * s + ε)
  ring

/-- The wave identity of `#wave`: `ψ_ε'' + ψ_ε = -((1 + ε)² - 1) ψ_ε` at every `s`. -/
theorem perturbedSine_wave (ε s : ℝ) :
    deriv (deriv (perturbedSine ε)) s + perturbedSine ε s =
      -((1 + ε) ^ 2 - 1) * perturbedSine ε s := by
  rw [deriv_deriv_perturbedSine]
  ring

/-- The strict wave inequality of `#wave`: where `ψ_ε(s) > 0` and `ε > 0`,
`ψ_ε''(s) + ψ_ε(s) < 0`, because `(1 + ε)² - 1 = 2ε + ε² > 0`. (The checks file shows the sum
is `0` for `ε = 0`, and positive at `ε = 1/10, s = -1/5`, where `ψ_ε < 0`.) -/
theorem perturbedSine_wave_neg {ε s : ℝ} (hε : 0 < ε) (hψ : 0 < perturbedSine ε s) :
    deriv (deriv (perturbedSine ε)) s + perturbedSine ε s < 0 := by
  rw [perturbedSine_wave]
  have hc : 0 < (1 + ε) ^ 2 - 1 := by nlinarith
  nlinarith [mul_pos hc hψ]

/-- Positivity of the perturbed sine (`#wave`): for `ε > 0` and
`0 ≤ s ≤ (π/2 - ε) / (1 + ε)`, the argument `(1 + ε) s + ε` lies in `[ε, π/2]`, so
`ψ_ε(s) > 0`. -/
theorem perturbedSine_pos {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s)
    (hsb : s ≤ (Real.pi / 2 - ε) / (1 + ε)) : 0 < perturbedSine ε s := by
  have h1 : 0 < 1 + ε := by linarith
  have h2 : s * (1 + ε) ≤ Real.pi / 2 - ε := (le_div_iff₀ h1).mp hsb
  have h3 : 0 ≤ (1 + ε) * s := mul_nonneg h1.le hs
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith
  · linarith [Real.pi_pos]

/-- The perturbed sine is increasing where the page uses it (`#wave`): for `ε > 0` and
`0 ≤ s < (π/2 - ε) / (1 + ε)`, the argument lies in `[ε, π/2)`, where the cosine is positive,
so `ψ_ε'(s) > 0`. -/
theorem deriv_perturbedSine_pos {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s)
    (hsb : s < (Real.pi / 2 - ε) / (1 + ε)) : 0 < deriv (perturbedSine ε) s := by
  have h1 : 0 < 1 + ε := by linarith
  have h2 : s * (1 + ε) < Real.pi / 2 - ε := (lt_div_iff₀ h1).mp hsb
  have h3 : 0 ≤ (1 + ε) * s := mul_nonneg h1.le hs
  rw [(hasDerivAt_perturbedSine ε s).deriv]
  refine mul_pos h1 (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · linarith [Real.pi_pos]
  · linarith

/-! ### The tilted sine (`#wave`, equality part of `#rise`) -/

/-- The tilted sine `ψ(s) = (1 + η) sin s - δ cos s - η` of `#wave`. The term `-δ cos s` tilts
the graph at `π/2` and keeps `ψ'' + ψ` unchanged; the terms in `η` make `ψ'' + ψ = -η`. -/
noncomputable def tiltedSine (η δ s : ℝ) : ℝ :=
  (1 + η) * Real.sin s - δ * Real.cos s - η

/-- First derivative of the tilted sine: `ψ'(s) = (1 + η) cos s + δ sin s`. -/
theorem hasDerivAt_tiltedSine (η δ s : ℝ) :
    HasDerivAt (tiltedSine η δ) ((1 + η) * Real.cos s + δ * Real.sin s) s := by
  have h := (((Real.hasDerivAt_sin s).const_mul (1 + η)).sub
    ((Real.hasDerivAt_cos s).const_mul δ)).sub_const η
  change HasDerivAt (fun t : ℝ => (1 + η) * Real.sin t - δ * Real.cos t - η) _ s
  convert h using 1
  ring

/-- The tilted sine keeps the height of the sine at `b = π/2`: `ψ(π/2) = 1`. -/
theorem tiltedSine_pi_div_two (η δ : ℝ) : tiltedSine η δ (Real.pi / 2) = 1 := by
  simp only [tiltedSine, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- The derivative of the tilted sine, `ψ'(s) = (1 + η) cos s + δ sin s`, as a value of
`deriv`. -/
theorem deriv_tiltedSine (η δ s : ℝ) :
    deriv (tiltedSine η δ) s = (1 + η) * Real.cos s + δ * Real.sin s :=
  (hasDerivAt_tiltedSine η δ s).deriv

/-- The tilt gives slope `δ` at `π/2`: `ψ'(π/2) = δ`. -/
theorem deriv_tiltedSine_pi_div_two (η δ : ℝ) :
    deriv (tiltedSine η δ) (Real.pi / 2) = δ := by
  rw [deriv_tiltedSine, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- The wave identity of the tilted sine: `ψ'' + ψ = -η` at every `s`, so the contact test is strict
when `η > 0`. -/
theorem tiltedSine_wave (η δ s : ℝ) :
    deriv (deriv (tiltedSine η δ)) s + tiltedSine η δ s = -η := by
  have hd : deriv (tiltedSine η δ) = fun t => (1 + η) * Real.cos t + δ * Real.sin t :=
    funext fun t => deriv_tiltedSine η δ t
  have h : HasDerivAt (fun t => (1 + η) * Real.cos t + δ * Real.sin t)
      ((1 + η) * -Real.sin s + δ * Real.cos s) s :=
    ((Real.hasDerivAt_cos s).const_mul (1 + η)).add ((Real.hasDerivAt_sin s).const_mul δ)
  rw [hd, h.deriv]
  simp only [tiltedSine]
  ring

/-- Small changes keep `ψ(a) > 0` (`#wave`): if `η, δ ≥ 0` and `η + δ < sin a`, then
`ψ(a) ≥ sin a - η - δ > 0`. The hypothesis `δ ≥ 0` bounds `-δ cos a ≥ -δ`, and `η ≥ 0` bounds
`η sin a - η ≥ -η`. -/
theorem tiltedSine_pos_of_small {η δ a : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hsmall : η + δ < Real.sin a) : 0 < tiltedSine η δ a := by
  unfold tiltedSine
  nlinarith [mul_nonneg hδ (sub_nonneg.2 (Real.cos_le_one a)),
    mul_nonneg hη (show 0 ≤ Real.sin a by linarith)]

/-- The tilted sine is positive and increasing on `[a, π/2]` (`#wave`). If `0 ≤ a`, `η ≥ 0`,
`δ > 0` and `ψ(a) > 0`, then for every `s ∈ [a, π/2]`, `ψ(s) > 0` and `ψ'(s) > 0`. On
`[0, π/2)` the term `(1 + η) cos s` is positive; at `π/2` the slope is `δ > 0`. Positivity of
`ψ` follows since `ψ` is increasing, so `ψ(s) ≥ ψ(a)`. (The checks file shows
`ψ(a) < 0` for `η = δ = a = 1/20`, so the hypothesis `ψ(a) > 0` is not automatic.) -/
theorem tiltedSine_pos_and_deriv_pos {η δ a : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hψa : 0 < tiltedSine η δ a) :
    ∀ s ∈ Set.Icc a (Real.pi / 2), 0 < tiltedSine η δ s ∧ 0 < deriv (tiltedSine η δ) s := by
  have hd : ∀ t ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv (tiltedSine η δ) t := by
    intro t ht
    rw [deriv_tiltedSine]
    have hs : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    rcases lt_or_eq_of_le ht.2 with h | h
    · have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], h⟩
      nlinarith [mul_nonneg hδ.le hs, mul_nonneg hη hc.le]
    · rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]
      linarith
  have hmono : StrictMonoOn (tiltedSine η δ) (Set.Icc a (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hasDerivAt_tiltedSine η δ t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact hd t ⟨ha.trans ht.1.le, ht.2.le⟩)
  intro s hs
  refine ⟨lt_of_lt_of_le hψa ?_, hd s ⟨ha.trans hs.1, hs.2⟩⟩
  exact hmono.monotoneOn ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1

/-! ### The ends of a segment from a minimum to a maximum (`#ends`) -/

/-- The comparison `g(h) = 2 cos h` of `#ends` has `g(0) = 2`, `g'(0) = 0` and `g''(0) = -2`. -/
theorem two_cos_jet :
    2 * Real.cos 0 = 2 ∧ deriv (fun h : ℝ => 2 * Real.cos h) 0 = 0 ∧
      deriv (deriv (fun h : ℝ => 2 * Real.cos h)) 0 = -2 := by
  have hd : deriv (fun h : ℝ => 2 * Real.cos h) = fun h => -(2 * Real.sin h) := by
    funext h
    exact ((Real.hasDerivAt_cos h).const_mul 2).deriv.trans (by ring)
  have h2 : HasDerivAt (fun h : ℝ => -(2 * Real.sin h)) (-(2 * Real.cos 0)) 0 :=
    ((Real.hasDerivAt_sin 0).const_mul 2).neg
  refine ⟨by simp, ?_, ?_⟩
  · rw [hd]
    simp
  · rw [hd, h2.deriv]
    simp

/-- One-sided second-derivative comparison at a contact end (`#ends`). Let `F` have derivative
`F'` on `[0, r)` and let `F'` have derivative `F₂` at `0`. If `F(0) = 2`, `F'(0) = 0` and
`F(h) ≤ 2 cos h` for `0 < h < r`, then `F₂ ≤ -2`, the second derivative of `2 cos h` at `0`.
On the page `F(h) = u(γ(π - h)) - u(γ(h))`, so `F₂ = H_q(T,T) - H_p(T,T)`; that identification
is not proved here.

Proof: otherwise `G = F - 2 cos` has `G(0) = 0`, `G'(0) = 0` and `G''(0) = F₂ + 2 > 0`, so `G' > 0`
on some `(0, t)`, `G` is strictly increasing on `[0, t]`, and `G(t) > 0`, contradicting the
comparison. -/
theorem second_deriv_le_of_le_two_cos {F F' : ℝ → ℝ} {F₂ r : ℝ} (hr : 0 < r)
    (hF : ∀ h ∈ Set.Ico 0 r, HasDerivAt F (F' h) h) (hF' : HasDerivAt F' F₂ 0)
    (h0 : F 0 = 2) (h1 : F' 0 = 0) (hle : ∀ h ∈ Set.Ioo 0 r, F h ≤ 2 * Real.cos h) :
    F₂ ≤ -2 := by
  by_contra hcon
  have hpos : 0 < F₂ + 2 := by linarith [not_le.mp hcon]
  have hG : ∀ h ∈ Set.Ico 0 r,
      HasDerivAt (fun t => F t - 2 * Real.cos t) (F' h + 2 * Real.sin h) h := by
    intro h hh
    convert (hF h hh).sub ((Real.hasDerivAt_cos h).const_mul 2) using 1
    ring
  have hG' : HasDerivAt (fun t => F' t + 2 * Real.sin t) (F₂ + 2) 0 := by
    convert hF'.add ((Real.hasDerivAt_sin 0).const_mul 2) using 1
    simp
  have hev : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      0 < slope (fun t => F' t + 2 * Real.sin t) 0 h :=
    ((hasDerivAt_iff_tendsto_slope.mp hG').mono_left (nhdsGT_le_nhdsNE 0)).eventually
      (eventually_gt_nhds hpos)
  have hS : {h : ℝ | 0 < F' h + 2 * Real.sin h} ∈ nhdsWithin 0 (Set.Ioi 0) := by
    filter_upwards [hev, self_mem_nhdsWithin] with h hslope hh
    exact pos_of_slope_pos (f := fun t => F' t + 2 * Real.sin t) hh hslope (by simp [h1])
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
  have hu0 : 0 < u := hu
  set t := min u r / 2 with ht_def
  have ht0 : 0 < t := by positivity
  have htu : t < u := by
    have := min_le_left u r
    linarith
  have htr : t < r := by
    have := min_le_right u r
    linarith
  have hmono : StrictMonoOn (fun t => F t - 2 * Real.cos t) (Set.Icc 0 t) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hG x ⟨hx.1, hx.2.trans_lt htr⟩).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hG x ⟨hx.1.le, hx.2.trans htr⟩).deriv]
        exact hsub ⟨hx.1, hx.2.trans htu⟩)
  have hlt := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  simp only [Real.cos_zero, h0] at hlt
  linarith [hle t ⟨ht0, htr⟩]

/-- The trace step of `#ends`. Let `d₀ = H_q(T,T) - H_p(T,T)` and `dᵢ` (`i ≥ 1`) the transverse
differences in an orthonormal frame. If the entries sum to `-2` (the difference of the traces,
since `Δu = -u` and `u(q) - u(p) = 2`), `d₀ ≤ -2`, and every `dᵢ ≤ 0` for `i ≥ 1`, then
`d₀ = -2` and every `dᵢ = 0`. Here the `dᵢ` are arbitrary reals indexed by `Fin (n + 1)`; their
geometric meaning is not proved here. -/
theorem trace_step {n : ℕ} (d : Fin (n + 1) → ℝ) (hsum : (∑ i, d i) = -2) (h0 : d 0 ≤ -2)
    (hrest : ∀ i : Fin n, d i.succ ≤ 0) : d 0 = -2 ∧ ∀ i : Fin n, d i.succ = 0 := by
  rw [Fin.sum_univ_succ] at hsum
  have hle : (∑ i : Fin n, d i.succ) ≤ 0 := Finset.sum_nonpos fun i _ => hrest i
  have hzero : (∑ i : Fin n, d i.succ) = 0 := by linarith
  refine ⟨by linarith, fun i => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hrest j).mp hzero i (Finset.mem_univ i)

/-! ### The gradient at a contact pair (`#unique`) -/

/-- On `(0, π/2)` the cosine takes values in `(0, 1)` and is injective. On the page,
`∇u(x) = cos s T` at a contact pair with `0 < s < π/2`, so `|∇u(x)| = cos s` determines `s`;
that gradient identity and the uniqueness of the partner `exp_x(2sT)` are not proved here. -/
theorem cos_mem_Ioo_and_injOn :
    (∀ s ∈ Set.Ioo 0 (Real.pi / 2), Real.cos s ∈ Set.Ioo 0 1) ∧
      Set.InjOn Real.cos (Set.Ioo 0 (Real.pi / 2)) := by
  refine ⟨fun s hs => ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩, ?_⟩,
    Real.injOn_cos.mono (Set.Ioo_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])))⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  nlinarith [Real.sin_sq_add_cos_sq s, Real.cos_le_one s, mul_pos hsin hsin]

end RicciFlow.Analysis.HangWangSineTests
