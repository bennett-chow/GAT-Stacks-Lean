/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.EscapingHorn

/-! # The escaping horn: motion and the energy integral in time

Source: the harmonic map heat flow decay page of the DG Stacks Project,
`threetheorems/geometric-analysis/harmonic-maps/decay.html#counterexample`, with the details
`#infinite-time` and `#curvature-bound`.

**The setting.** On `ℝ × S¹` with the metric `dr² + a(r)² dθ²`, `a(r) = exp(-r - eʳ)`, the
loop `u(x, t) = (r(t), x)` moves by the harmonic map heat flow when `r' = -a a'`. Since
`a' = -(1 + eʳ) a` (`hasDerivAt_hornProfile`), this is `r' = b(r)` with radial speed
`b(r) = (1 + eʳ) a(r)²`. The energy of the loop is `E(t) = π a(r(t))²`. Throughout, `r` is
any function with `r(0) = 0` and `r'(t) = b(r(t))` for `t ≥ 0`. That such a solution exists
(by inverting the travel time `R ↦ ∫₀ᴿ dρ / b`) is not proved here.

**Motion (`escapingHorn_motion`).** The speed `b` is positive, so `r` is strictly increasing on
`[0, ∞)` and `r ≥ 0` there. Since `b ≤ b(0) = 2e⁻²` on `[0, ∞)` (`hornSpeed_escape`), the
function `2e⁻² t - r(t)` is nondecreasing, so `r(t) ≤ 2e⁻² t`. And `r → ∞`: if `r < M` on
`[0, ∞)`, then `b(r(t)) > b(M) > 0` because `b` is strictly decreasing, so `r(t) ≥ b(M) t`,
which exceeds `M` at `t = |M| / b(M)`.

**Energy (`escapingHorn_energy`).** The page computes `∫₀^∞ E dt` by changing from `t` to `r`.
We avoid the change of variables theorem: the function `F(t) = -π log(1 + e^{-r(t)})` has
`F' = π e^{-r} r' / (1 + e^{-r}) = π b(r) / (1 + eʳ) = π a(r)² = E`. So for `T ≥ 0`,
`∫₀ᵀ E dt = π (log 2 - log(1 + e^{-r(T)})) = π ∫₀^{r(T)} dρ / (1 + e^ρ)`, which is the page's
change of variables up to the finite radius `r(T)`. Since `r → ∞`, `F → 0`, and so `E` is
integrable on `(0, ∞)` with `∫₀^∞ E dt = π log 2`; also `E → 0`.

**Contrast (`expProfile_energy_not_integrable`).** For `K > 0` the profile `a_K(ρ) = e^{-Kρ}`
has curvature `-a_K''/a_K = -K²`, bounded below. The loop `r_K(t) = log(1 + 2K²t) / (2K)`
solves `r_K' = -a_K a_K' = K a_K(r_K)²` with `r_K(0) = 0`, escapes to infinity, and has energy
`π a_K(r_K(t))² = π / (1 + 2K²t)`, which is not integrable on `(0, ∞)`: its antiderivative
`π log(1 + 2K²t) / (2K²)` is unbounded. This is one instance of the page's `#curvature-bound`
discussion; the page's general argument for every profile with curvature `≥ -K²` is not proved
here.
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Filter Topology

/-- **A comparison principle on `[0, ∞)`.** If `g' ≥ 0` is the derivative of `g` at every
`t ≥ 0`, then `g(0) ≤ g(t)` for every `t ≥ 0`. This is the mean value inequality on `[0, t]`. -/
theorem le_of_hasDerivAt_nonneg_Ici {g g' : ℝ → ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t) (hg' : ∀ t : ℝ, 0 ≤ t → 0 ≤ g' t)
    {t : ℝ} (ht : 0 ≤ t) : g 0 ≤ g t := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ici 0)
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) (fun s hs => ?_)
    (mem_Ici.2 le_rfl) ht ht
  · rw [interior_Ici] at hs ⊢
    exact (hg s hs.out.le).hasDerivWithinAt
  · rw [interior_Ici] at hs
    exact hg' s hs.out.le

/-- **Motion of the escaping loop.** Let `r(0) = 0` and `r'(t) = b(r(t))` for `t ≥ 0`, where
`b(ρ) = (1 + e^ρ) a(ρ)²` and `a(ρ) = exp(-ρ - e^ρ)` is the horn profile. Then `r` is strictly
increasing on `[0, ∞)` (because `b > 0`), `0 ≤ r(t) ≤ 2e⁻² t` for `t ≥ 0` (because
`b ≤ b(0) = 2e⁻²` on `[0, ∞)` and `r ≥ 0`), and `r(t) → ∞` as `t → ∞` (because `b` is strictly
decreasing and positive, so a bounded `r` would have speed bounded below). The hypothesis
`r(0) = 0` fixes the starting circle. -/
theorem escapingHorn_motion {r : ℝ → ℝ} (hr0 : r 0 = 0)
    (hr : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt r ((1 + Real.exp (r t)) * Real.exp (-r t - Real.exp (r t)) ^ 2) t) :
    StrictMonoOn r (Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ r t ∧ r t ≤ 2 * Real.exp (-2) * t) ∧
      Tendsto r atTop atTop := by
  obtain ⟨hpos, -, hanti, -, hle, -⟩ :=
    hornSpeed_escape (fun ρ : ℝ => (1 + Real.exp ρ) * Real.exp (-ρ - Real.exp ρ) ^ 2)
      fun _ => rfl
  have hmono : StrictMonoOn r (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht => (hr t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hr t ht.out.le).deriv]
    exact hpos (r t)
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t := fun t ht =>
    hr0 ▸ hmono.monotoneOn (mem_Ici.2 le_rfl) ht ht
  refine ⟨hmono, fun t ht => ⟨hnn t ht, ?_⟩, ?_⟩
  · -- `2e⁻² s - r s` is nondecreasing on `[0, ∞)`
    have h := le_of_hasDerivAt_nonneg_Ici (g := fun s => 2 * Real.exp (-2) * s - r s)
      (g' := fun s => 2 * Real.exp (-2) * 1 -
        (1 + Real.exp (r s)) * Real.exp (-r s - Real.exp (r s)) ^ 2)
      (fun s hs => ((hasDerivAt_id' s).const_mul _).sub (hr s hs))
      (fun s hs => by have := hle (r s) (hnn s hs); linarith) ht
    simp only [mul_zero, hr0, sub_zero] at h
    linarith
  · refine tendsto_atTop_atTop.2 fun M => ?_
    by_cases h : ∃ T : ℝ, 0 ≤ T ∧ M ≤ r T
    · obtain ⟨T, hT, hMT⟩ := h
      exact ⟨T, fun t ht => hMT.trans (hmono.monotoneOn hT (hT.trans ht) ht)⟩
    · push Not at h
      exfalso
      -- the speed at radius `M` bounds the speed below while `r < M`
      have hc0 : 0 < (1 + Real.exp M) * Real.exp (-M - Real.exp M) ^ 2 := hpos M
      have key : ∀ t : ℝ, 0 ≤ t →
          (1 + Real.exp M) * Real.exp (-M - Real.exp M) ^ 2 * t ≤ r t := by
        intro t ht
        have h2 := le_of_hasDerivAt_nonneg_Ici
          (g := fun s => r s - (1 + Real.exp M) * Real.exp (-M - Real.exp M) ^ 2 * s)
          (g' := fun s => (1 + Real.exp (r s)) * Real.exp (-r s - Real.exp (r s)) ^ 2 -
            (1 + Real.exp M) * Real.exp (-M - Real.exp M) ^ 2 * 1)
          (fun s hs => (hr s hs).sub ((hasDerivAt_id' s).const_mul _))
          (fun s hs => by have := hanti (h s hs); linarith) ht
        simp only [mul_zero, hr0, sub_zero] at h2
        linarith
      have ht : 0 ≤ |M| / ((1 + Real.exp M) * Real.exp (-M - Real.exp M) ^ 2) := by
        positivity
      have h3 := key _ ht
      rw [mul_div_cancel₀ _ hc0.ne'] at h3
      linarith [le_abs_self M, h _ ht]

/-- The antiderivative used for the energy integral: `ρ ↦ -log(1 + e^{-ρ})` has derivative
`1 / (1 + e^ρ)`, since `e^{-ρ} / (1 + e^{-ρ}) = 1 / (e^ρ + 1)`. -/
theorem hasDerivAt_neg_log_one_add_exp_neg (x : ℝ) :
    HasDerivAt (fun ρ : ℝ => -Real.log (1 + Real.exp (-ρ))) (1 / (1 + Real.exp x)) x := by
  have hne : (1 : ℝ) + Real.exp (-x) ≠ 0 := by positivity
  refine ((((hasDerivAt_neg' x).exp).const_add 1).log hne).neg.congr_deriv ?_
  rw [Real.exp_neg]
  field_simp
  ring

/-- **Energy of the escaping loop.** Let `r(0) = 0` and `r'(t) = b(r(t))` for `t ≥ 0` as in
`escapingHorn_motion`, and let `E(t) = π a(r(t))²` with `a(ρ) = exp(-ρ - e^ρ)`.
1. For `T ≥ 0`, `∫₀ᵀ E dt = π (log 2 - log(1 + e^{-r(T)})) = π ∫₀^{r(T)} dρ / (1 + e^ρ)`.
   The proof differentiates `F(t) = -π log(1 + e^{-r(t)})` along the solution: the chain rule
   gives `F' = π b(r) / (1 + e^r) = π a(r)²`. The hypothesis `r(0) = 0` gives `F(0) = -π log 2`.
2. `E` is integrable on `(0, ∞)` and `∫₀^∞ E dt = π log 2`, because `E ≥ 0` and `F(t) → 0`,
   which uses `r → ∞` from `escapingHorn_motion`.
3. `E(t) → 0` as `t → ∞`. -/
theorem escapingHorn_energy {r : ℝ → ℝ} (hr0 : r 0 = 0)
    (hr : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt r ((1 + Real.exp (r t)) * Real.exp (-r t - Real.exp (r t)) ^ 2) t) :
    (∀ T : ℝ, 0 ≤ T →
        ∫ t in (0 : ℝ)..T, Real.pi * Real.exp (-r t - Real.exp (r t)) ^ 2 =
            Real.pi * (Real.log 2 - Real.log (1 + Real.exp (-r T))) ∧
          ∫ t in (0 : ℝ)..T, Real.pi * Real.exp (-r t - Real.exp (r t)) ^ 2 =
            Real.pi * ∫ ρ in (0 : ℝ)..r T, 1 / (1 + Real.exp ρ)) ∧
      IntegrableOn (fun t : ℝ => Real.pi * Real.exp (-r t - Real.exp (r t)) ^ 2) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.pi * Real.exp (-r t - Real.exp (r t)) ^ 2 =
        Real.pi * Real.log 2 ∧
      Tendsto (fun t : ℝ => Real.pi * Real.exp (-r t - Real.exp (r t)) ^ 2) atTop (𝓝 0) := by
  have hrt : Tendsto r atTop atTop := (escapingHorn_motion hr0 hr).2.2
  -- `F(t) = π (-log(1 + e^{-r(t)}))` is an antiderivative of the energy
  have hF : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s : ℝ => Real.pi * -Real.log (1 + Real.exp (-r s)))
        (Real.pi * Real.exp (-r t - Real.exp (r t)) ^ 2) t := by
    intro t ht
    refine (((hasDerivAt_neg_log_one_add_exp_neg (r t)).comp t (hr t ht)).const_mul
      Real.pi).congr_deriv ?_
    have : (0 : ℝ) < 1 + Real.exp (r t) := by positivity
    field_simp
  have hrc : ContinuousOn r (Ici 0) := fun t ht => (hr t ht).continuousAt.continuousWithinAt
  have hEc : ContinuousOn (fun t : ℝ => Real.pi * Real.exp (-r t - Real.exp (r t)) ^ 2)
      (Ici 0) := by fun_prop
  have hFlim : Tendsto (fun s : ℝ => Real.pi * -Real.log (1 + Real.exp (-r s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => 1 + Real.exp (-r s)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (Real.tendsto_exp_neg_atTop_nhds_zero.comp hrt)
    simpa using ((h1.log one_ne_zero).neg).const_mul Real.pi
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ Real.pi * Real.exp (-r t - Real.exp (r t)) ^ 2 :=
    fun t _ => by positivity
  refine ⟨fun T hT => ?_, integrableOn_Ioi_deriv_of_nonneg' (fun t ht => hF t ht) hnonneg hFlim,
    ?_, ?_⟩
  · have hsub : uIcc 0 T ⊆ Ici 0 := by
      rw [uIcc_of_le hT]
      exact Icc_subset_Ici_self
    have h1 : ∫ t in (0 : ℝ)..T, Real.pi * Real.exp (-r t - Real.exp (r t)) ^ 2 =
        Real.pi * (Real.log 2 - Real.log (1 + Real.exp (-r T))) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hF t (hsub ht))
        ((hEc.mono hsub).intervalIntegrable)]
      simp only [hr0, neg_zero, Real.exp_zero]
      norm_num
      ring
    have h2 : ∫ ρ in (0 : ℝ)..r T, 1 / (1 + Real.exp ρ) =
        Real.log 2 - Real.log (1 + Real.exp (-r T)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_neg_log_one_add_exp_neg x)
        ((continuous_const.div (by fun_prop) fun ρ => by positivity).intervalIntegrable _ _)]
      simp only [neg_zero, Real.exp_zero]
      norm_num
      ring
    exact ⟨h1, h1.trans (by rw [h2])⟩
  · rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t ht => hF t ht) hnonneg hFlim]
    simp only [hr0, neg_zero, Real.exp_zero]
    norm_num
  · -- `-ρ - e^ρ ≤ -ρ → -∞`, so `a(ρ) → 0` as `ρ → ∞`
    have ha : Tendsto (fun ρ : ℝ => Real.pi * Real.exp (-ρ - Real.exp ρ) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun ρ : ℝ => -ρ - Real.exp ρ) atTop atBot :=
        tendsto_atBot_mono (fun ρ => by linarith [Real.exp_pos ρ]) tendsto_neg_atTop_atBot
      simpa using ((Real.tendsto_exp_atBot.comp h1).pow 2).const_mul Real.pi
    exact ha.comp hrt

/-- **Contrast: curvature bounded below gives infinite energy.** Fix `K > 0` and the profile
`a_K(ρ) = e^{-Kρ}`, whose curvature `-a_K''/a_K` is the constant `-K²`. The loop with radius
`r_K(t) = log(1 + 2K²t) / (2K)` starts at `r_K(0) = 0` and moves by `r_K' = K a_K(r_K)²`,
which is `-a_K a_K'` at `r_K` since `a_K' = -K a_K`; the formula needs `1 + 2K²t > 0`, which
holds for `t ≥ 0`. It escapes, `r_K → ∞`, and its energy is `π a_K(r_K(t))² = π / (1 + 2K²t)`.
This energy is not integrable on `(0, ∞)`: an integrable derivative would give its
antiderivative `π log(1 + 2K²t) / (2K²)` a finite limit. The hypothesis `K > 0` is used for the
division by `2K`, for `r_K → ∞` and for the divergence. -/
theorem expProfile_energy_not_integrable {K : ℝ} {rK : ℝ → ℝ} (hK : 0 < K)
    (hrK : ∀ t : ℝ, rK t = Real.log (1 + 2 * K ^ 2 * t) / (2 * K)) :
    (∀ ρ : ℝ, -deriv (deriv fun x : ℝ => Real.exp (-K * x)) ρ / Real.exp (-K * ρ) = -K ^ 2) ∧
      rK 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt rK (K * Real.exp (-K * rK t) ^ 2) t) ∧
      Tendsto rK atTop atTop ∧
      (∀ t : ℝ, 0 ≤ t → Real.pi * Real.exp (-K * rK t) ^ 2 = Real.pi / (1 + 2 * K ^ 2 * t)) ∧
      ¬ IntegrableOn (fun t : ℝ => Real.pi * Real.exp (-K * rK t) ^ 2) (Ioi 0) := by
  obtain rfl : rK = fun t : ℝ => Real.log (1 + 2 * K ^ 2 * t) / (2 * K) := funext hrK
  -- the profile and its derivatives
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-K * x)) (-K * Real.exp (-K * x)) x :=
    fun x => (((hasDerivAt_id' x).const_mul (-K)).exp).congr_deriv (by ring)
  have hd : deriv (fun x : ℝ => Real.exp (-K * x)) = fun x : ℝ => -K * Real.exp (-K * x) :=
    funext fun x => (h1 x).deriv
  -- the energy identity `a_K(r_K(t))² = 1 / (1 + 2K²t)`
  have hE : ∀ t : ℝ, 0 ≤ t →
      Real.exp (-K * (Real.log (1 + 2 * K ^ 2 * t) / (2 * K))) ^ 2 = (1 + 2 * K ^ 2 * t)⁻¹ := by
    intro t ht
    have hpos : 0 < 1 + 2 * K ^ 2 * t := by positivity
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (-K * (Real.log (1 + 2 * K ^ 2 * t) / (2 * K))) =
        -Real.log (1 + 2 * K ^ 2 * t) := by
      push_cast
      field_simp
    rw [this, Real.exp_neg, Real.exp_log hpos]
  -- the antiderivative of the energy along the loop
  have hlog : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s : ℝ => Real.log (1 + 2 * K ^ 2 * s))
      (2 * K ^ 2 * 1 / (1 + 2 * K ^ 2 * t)) t := fun t ht =>
    (((hasDerivAt_id' t).const_mul (2 * K ^ 2)).const_add 1).log (by positivity)
  have hlim : Tendsto (fun s : ℝ => Real.log (1 + 2 * K ^ 2 * s)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by positivity)))
  refine ⟨fun ρ => ?_, by simp, fun t ht => ?_, hlim.atTop_div_const (by positivity),
    fun t ht => by rw [hE t ht, div_eq_mul_inv], fun hint => ?_⟩
  · rw [hd, ((h1 ρ).const_mul (-K)).deriv]
    have := Real.exp_pos (-K * ρ)
    field_simp
  · refine ((hlog t ht).div_const (2 * K)).congr_deriv ?_
    rw [hE t ht]
    field_simp
  · have hG : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt
        (fun s : ℝ => Real.pi / (2 * K ^ 2) * Real.log (1 + 2 * K ^ 2 * s))
        (Real.pi * Real.exp (-K * (Real.log (1 + 2 * K ^ 2 * t) / (2 * K))) ^ 2) t := by
      intro t ht
      refine ((hlog t ht.out.le).const_mul _).congr_deriv ?_
      rw [hE t ht.out.le]
      field_simp
    exact not_tendsto_nhds_of_tendsto_atTop (hlim.const_mul_atTop (by positivity)) _
      (tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hG hint)

end RicciFlow.Analysis
