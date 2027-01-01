/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.HeatKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The weighted-energy (Davies–Gaffney) route to the exponent `1/4`

Let `u` solve the heat equation `∂ₜ u = Δu` on a closed Riemannian manifold, let `ψ` be a
Lipschitz weight with `|∇ψ| ≤ 1`, and for a parameter `a ≥ 0` put `w = e^{aψ}` and
`E(t) = ∫ w² u² dV`.  Differentiating and integrating by parts gives
`½ E′ = −∫ ⟨∇(w²u), ∇u⟩ dV`.  This file proves the finite-dimensional and one-variable steps
of the argument that turn this into the Davies–Gaffney two-set bound
`∫_B P_t 1_A ≤ √(|A| |B|) · e^{−ρ²/(4t)}`, where `ρ` is the distance between the sets.

* `inner_weighted_eq`: the pointwise identity behind the integration by parts,
  `⟨w² Y + 2wu X, Y⟩ = |wY + uX|² − u²|X|²`, for `X = ∇w` and `Y = ∇u` (so that
  `∇(w²u) = w²∇u + 2wu∇w` and `∇(wu) = w∇u + u∇w`).
* `sq_mul_norm_sq_le`, `neg_inner_weighted_le`: if `∇w = a w ∇ψ` with `|∇ψ| ≤ 1`, the
  integrand satisfies `−⟨∇(w²u), ∇u⟩ ≤ a² w² u²`, hence `E′ ≤ 2a² E` after integration.
* `gronwall_step`: `E′ ≤ 2a² E` on `(0, t)` gives `E(t) ≤ e^{2a²t} E(0)`.
* `isLeast_exp_sq_sub`: completing the square, `a²t − aρ = t(a − ρ/(2t))² − ρ²/(4t)`, so the
  least value of `e^{a²t − aρ}` over `a ≥ 0` is `e^{−ρ²/(4t)}`, attained at `a = ρ/(2t) ≥ 0`.
* `two_set_bound`: the abstract assembly.  If for every `a ≥ 0` the weighted energy obeys the
  differential inequality with starting value `|A|`, and Cauchy–Schwarz gives
  `X ≤ |B|^{1/2} e^{−aρ} E_a(t)^{1/2}`, then `X ≤ √(|A| |B|) e^{−ρ²/(4t)}`.
* `neg_four_mul_log_heatKernel`, `tendsto_neg_four_mul_log_heatKernel`: Varadhan's formula
  `lim_{t↓0} −4t log p_t(x, y) = |x − y|²` for the Euclidean heat kernel, via the exact identity
  `−4t log p_t(x, y) = |x − y|² + 2nt log(4πt)` and `t log t → 0`.

The Lipschitz bound `|∇ψ| ≤ 1` is what fixes the constant `1/4`: with `|∇ψ| ≤ L` the same route
gives `E′ ≤ 2a²L²E` and the exponent `−ρ²/(4L²t)`.

Source: Differential Geometry Stacks Project,
`geometric-analysis/harmonic-functions/davies.html#upper` and `#limit` (ricciflow.org);
Grigor'yan, *Estimates of heat kernels on Riemannian manifolds*, Theorem 3.2.
-/

namespace RicciFlow.Analysis.DaviesGaffney

/-- **Pointwise integration-by-parts identity.**  In a real inner product space, with `X = ∇w`
and `Y = ∇u` at a point (so `w² Y + 2wu X = ∇(w²u)` and `wY + uX = ∇(wu)`),
`⟨w² Y + 2wu X, Y⟩ = |wY + uX|² − u² |X|²`.  Integrated against the heat equation this is
`−∫⟨∇(w²u), ∇u⟩ = −∫|∇(wu)|² + ∫u²|∇w|²`.  No hypothesis is needed: it is pure algebra. -/
theorem inner_weighted_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w u : ℝ) (X Y : V) :
    inner ℝ (w ^ 2 • Y + (2 * w * u) • X) Y = ‖w • Y + u • X‖ ^ 2 - u ^ 2 * ‖X‖ ^ 2 := by
  have h1 : ‖w • Y + u • X‖ ^ 2 =
      w ^ 2 * ‖Y‖ ^ 2 + 2 * (w * u) * inner ℝ X Y + u ^ 2 * ‖X‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm X Y, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

/-- **The weight's gradient term.**  If `X = (a w) • Z` with `|Z| ≤ 1` (that is,
`∇w = a w ∇ψ` for `w = e^{aψ}` and `|∇ψ| ≤ 1`), then `u² |X|² ≤ a² w² u²`.  The hypothesis
`|Z| ≤ 1` is the Lipschitz bound on the weight `ψ`; it is the only place the size of `∇ψ`
enters. -/
theorem sq_mul_norm_sq_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a w u : ℝ) (X Z : V) (hX : X = (a * w) • Z) (hZ : ‖Z‖ ≤ 1) :
    u ^ 2 * ‖X‖ ^ 2 ≤ a ^ 2 * w ^ 2 * u ^ 2 := by
  subst hX
  have hZ2 : ‖Z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg Z) hZ
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  calc u ^ 2 * ((a * w) ^ 2 * ‖Z‖ ^ 2) = (a * w) ^ 2 * u ^ 2 * ‖Z‖ ^ 2 := by ring
    _ ≤ (a * w) ^ 2 * u ^ 2 * 1 := by gcongr
    _ = a ^ 2 * w ^ 2 * u ^ 2 := by ring

/-- **The integrand of `½E′` is at most `a² w² u²`.**  With `X = ∇w = a w ∇ψ`, `|∇ψ| ≤ 1`
(`hX`, `hZ`) and `Y = ∇u`, we have `−⟨∇(w²u), ∇u⟩ ≤ a² w² u²`: by `inner_weighted_eq` the
left side is `−|∇(wu)|² + u²|∇w|²`, we drop the first (nonpositive) term and bound the second
by `sq_mul_norm_sq_le`.  Integrating gives `½E′ ≤ a² E`. -/
theorem neg_inner_weighted_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a w u : ℝ) (X Y Z : V) (hX : X = (a * w) • Z) (hZ : ‖Z‖ ≤ 1) :
    -inner ℝ (w ^ 2 • Y + (2 * w * u) • X) Y ≤ a ^ 2 * w ^ 2 * u ^ 2 := by
  rw [inner_weighted_eq]
  have h := sq_mul_norm_sq_le a w u X Z hX hZ
  nlinarith [sq_nonneg ‖w • Y + u • X‖]

/-- **Gronwall step.**  Let `E` be continuous on `[0, t]` (`hE`, with `0 ≤ t`), differentiable
on `(0, t)` with derivative `E′` (`hE'`), and satisfy `E′ ≤ 2a² E` there (`hle`).  Then
`E(t) ≤ e^{2a²t} E(0)`.  Proof: `s ↦ e^{−2a²s} E(s)` has derivative
`e^{−2a²s}(E′(s) − 2a²E(s)) ≤ 0` on `(0, t)`, so it is antitone on `[0, t]`. -/
theorem gronwall_step (a t : ℝ) (E E' : ℝ → ℝ) (ht : 0 ≤ t) (hE : ContinuousOn E (Set.Icc 0 t))
    (hE' : ∀ s ∈ Set.Ioo 0 t, HasDerivAt E (E' s) s)
    (hle : ∀ s ∈ Set.Ioo 0 t, E' s ≤ 2 * a ^ 2 * E s) :
    E t ≤ Real.exp (2 * a ^ 2 * t) * E 0 := by
  set c := 2 * a ^ 2 with hc
  set g : ℝ → ℝ := fun s => Real.exp (-c * s) * E s with hg
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE
  have hg_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt g (Real.exp (-c * s) * (E' s - c * E s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * s) * (-c)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-c)).exp
    convert h1.mul (hE' s hs) using 1
    ring
  have hanti : AntitoneOn g (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
    · rw [interior_Icc]
      intro s hs
      exact (hg_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hg_deriv s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle s hs])
  have hmono := hanti (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht) ht
  simp only [hg, mul_zero, Real.exp_zero, one_mul] at hmono
  calc E t = Real.exp (c * t) * (Real.exp (-c * t) * E t) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (c * t) * E 0 := by gcongr

/-- **Completing the square.**  For `t ≠ 0`, `a²t − aρ = t (a − ρ/(2t))² − ρ²/(4t)`. -/
theorem sq_sub_mul_eq (t ρ a : ℝ) (ht : t ≠ 0) :
    a ^ 2 * t - a * ρ = t * (a - ρ / (2 * t)) ^ 2 - ρ ^ 2 / (4 * t) := by
  field_simp
  ring

/-- **Optimizing the weight parameter.**  For `t > 0` and `ρ ≥ 0`, the least value of
`e^{a²t − aρ}` over `a ≥ 0` is `e^{−ρ²/(4t)}`.  By `sq_sub_mul_eq` the exponent is
`t(a − ρ/(2t))² − ρ²/(4t) ≥ −ρ²/(4t)` (this uses `t > 0`), with equality at `a = ρ/(2t)`,
which is admissible because `ρ ≥ 0` (also when `ρ = 0`). -/
theorem isLeast_exp_sq_sub (t ρ : ℝ) (ht : 0 < t) (hρ : 0 ≤ ρ) :
    IsLeast ((fun a : ℝ => Real.exp (a ^ 2 * t - a * ρ)) '' Set.Ici 0)
      (Real.exp (-ρ ^ 2 / (4 * t))) := by
  refine ⟨⟨ρ / (2 * t), div_nonneg hρ (by positivity), ?_⟩, ?_⟩
  · simp only
    congr 1
    field_simp
    ring
  · rintro _ ⟨a, -, rfl⟩
    simp only
    apply Real.exp_le_exp.2
    rw [sq_sub_mul_eq t ρ a ht.ne', neg_div]
    nlinarith [mul_nonneg ht.le (sq_nonneg (a - ρ / (2 * t)))]

/-- **Assembly of the Davies–Gaffney two-set bound.**  Fix `t > 0` and the separation `ρ ≥ 0`.
Suppose that for every weight parameter `a ≥ 0` the weighted energy `E a` is continuous on
`[0, t]`, differentiable on `(0, t)`, satisfies `E′ ≤ 2a² E` there (the integrated form of
`neg_inner_weighted_le`) and starts at `E a 0 = A` (the volume `|A|`, since `ψ = 0` on `A`).
Suppose also that the heat `X = ∫_B u(t)` obeys the Cauchy–Schwarz bound
`X ≤ |B|^{1/2} e^{−aρ} E_a(t)^{1/2}` (`ψ = ρ` on `B`).  Then
`X ≤ √(|A| |B|) e^{−ρ²/(4t)}`.  Only `a = ρ/(2t)` is used: `gronwall_step` gives
`E_a(t)^{1/2} ≤ e^{a²t} |A|^{1/2}`, and `a²t − aρ = −ρ²/(4t)` at that `a`.  No sign
hypotheses on `A`, `B` or `X` are needed (if `A < 0` then `√A = 0`). -/
theorem two_set_bound (t ρ A B X : ℝ) (E E' : ℝ → ℝ → ℝ) (ht : 0 < t) (hρ : 0 ≤ ρ)
    (hE : ∀ a, 0 ≤ a → ContinuousOn (E a) (Set.Icc 0 t))
    (hE' : ∀ a, 0 ≤ a → ∀ s ∈ Set.Ioo 0 t, HasDerivAt (E a) (E' a s) s)
    (hle : ∀ a, 0 ≤ a → ∀ s ∈ Set.Ioo 0 t, E' a s ≤ 2 * a ^ 2 * E a s)
    (h0 : ∀ a, 0 ≤ a → E a 0 = A)
    (hX : ∀ a, 0 ≤ a → X ≤ Real.sqrt B * Real.exp (-(a * ρ)) * Real.sqrt (E a t)) :
    X ≤ Real.sqrt (A * B) * Real.exp (-ρ ^ 2 / (4 * t)) := by
  set a := ρ / (2 * t) with ha_def
  have ha : 0 ≤ a := div_nonneg hρ (by positivity)
  have hG := gronwall_step a t (E a) (E' a) ht.le (hE a ha) (hE' a ha) (hle a ha)
  rw [h0 a ha] at hG
  have hsq : Real.sqrt (E a t) ≤ Real.exp (a ^ 2 * t) * Real.sqrt A := by
    calc Real.sqrt (E a t) ≤ Real.sqrt (Real.exp (2 * a ^ 2 * t) * A) := Real.sqrt_le_sqrt hG
      _ = Real.exp (a ^ 2 * t) * Real.sqrt A := by
        rw [Real.sqrt_mul (Real.exp_pos _).le, show 2 * a ^ 2 * t = a ^ 2 * t + a ^ 2 * t by ring,
          Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hAB : Real.sqrt B * Real.sqrt A ≤ Real.sqrt (A * B) := by
    rcases le_or_gt 0 A with hA | hA
    · rw [Real.sqrt_mul hA, mul_comm]
    · rw [Real.sqrt_eq_zero_of_nonpos hA.le, mul_zero]
      exact Real.sqrt_nonneg _
  have hmin : a ^ 2 * t - a * ρ = -ρ ^ 2 / (4 * t) := by
    rw [ha_def]
    field_simp
    ring
  calc X ≤ Real.sqrt B * Real.exp (-(a * ρ)) * Real.sqrt (E a t) := hX a ha
    _ ≤ Real.sqrt B * Real.exp (-(a * ρ)) * (Real.exp (a ^ 2 * t) * Real.sqrt A) := by gcongr
    _ = (Real.sqrt B * Real.sqrt A) * Real.exp (a ^ 2 * t - a * ρ) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.sqrt (A * B) * Real.exp (a ^ 2 * t - a * ρ) := by gcongr
    _ = Real.sqrt (A * B) * Real.exp (-ρ ^ 2 / (4 * t)) := by rw [hmin]

/-- **The Euclidean heat kernel's logarithm, exactly.**  For `t > 0` and
`p_t(x, y) = (4πt)^{−n/2} e^{−|x−y|²/(4t)}` (`HeatKernel.heatKernel n y t x`),
`−4t log p_t(x, y) = |x − y|² + 2nt log(4πt)`.  Positivity of `t` makes `p` positive, so
`HeatKernel.log_heatKernel` applies, and makes `4πt > 0` so the power's logarithm splits. -/
theorem neg_four_mul_log_heatKernel (n : ℕ) (y x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (ht : 0 < t) :
    -4 * t * Real.log (RicciFlow.Analysis.HeatKernel.heatKernel n y t x) =
      ‖x - y‖ ^ 2 + 2 * (n : ℝ) * t * Real.log (4 * Real.pi * t) := by
  rw [RicciFlow.Analysis.HeatKernel.log_heatKernel ht, Real.log_rpow (by positivity)]
  field_simp
  ring

/-- **Varadhan's formula for the Euclidean heat kernel.**
`lim_{t↓0} −4t log p_t(x, y) = |x − y|²`.  By `neg_four_mul_log_heatKernel` the difference is
`2nt log(4πt) = (n/(2π)) · (s log s)` with `s = 4πt ↓ 0`, and `s log s → 0`. -/
theorem tendsto_neg_four_mul_log_heatKernel (n : ℕ) (y x : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto
      (fun t : ℝ => -4 * t * Real.log (RicciFlow.Analysis.HeatKernel.heatKernel n y t x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖x - y‖ ^ 2)) := by
  have h4 : Filter.Tendsto (fun t : ℝ => 4 * Real.pi * t) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous fun t : ℝ => 4 * Real.pi * t := continuous_const.mul continuous_id
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Set.mem_Ioi.2 (mul_pos (by positivity) ht)
  have hl := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp h4
  have hlim : Filter.Tendsto (fun t : ℝ => ‖x - y‖ ^ 2 + 2 * (n : ℝ) / (4 * Real.pi) *
      (Real.log (4 * Real.pi * t) * (4 * Real.pi * t) ^ (1 : ℝ))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (‖x - y‖ ^ 2 + 2 * (n : ℝ) / (4 * Real.pi) * 0)) :=
    tendsto_const_nhds.add (hl.const_mul _)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [neg_four_mul_log_heatKernel n y x t ht, Real.rpow_one]
  field_simp

end RicciFlow.Analysis.DaviesGaffney
