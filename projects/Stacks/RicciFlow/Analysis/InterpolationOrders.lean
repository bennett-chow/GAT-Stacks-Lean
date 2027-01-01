/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Scalar steps in Hamilton's integral estimates for derivatives

Source: `foundations/shi-estimates/integral-interpolation.html` (sections *interpolate*,
*neighboring-orders*, *energy* and *from-integrals-to-points*). Hamilton's integral bounds for the
derivatives `∇ⁱ Rm` rest on a few real-number facts, proved here. No curvature, manifold or
integration by parts appears in this file: the geometric inequalities that produce the hypotheses
below are supplied in the text and are not proved here.

* `discrete_max_principle`. If a sequence `b₀, …, b_k` has `b₀ ≤ 0`, `b_k ≤ 0` and second
  differences `2 bᵢ - b_{i-1} - b_{i+1} ≤ L` for `0 < i < k`, then `bᵢ ≤ i (k - i) L / 2`.
  The comparison sequence `qᵢ = i (k - i) L / 2` has second difference exactly `L` and vanishes at
  both ends; `b - q` is discretely convex, so it lies below its endpoint values.
* `interpolation`. If `Aᵢ > 0` for `i ≤ k` and `Aᵢ² ≤ C A_{i-1} A_{i+1}` for `0 < i < k`, with
  `C > 0`, then `Aᵢ ≤ C^{i(k-i)/2} A₀^{1-i/k} A_k^{i/k}`. Apply the maximum principle to
  `log Aᵢ` minus its linear interpolant, with `L = log C`. `eq_zero_of_top_eq_zero` is the
  degenerate case `A_k = 0`.
* `holder_exponents_sum`, `sq_le_of_rpow_le`. If `2/pᵢ = 1/p_{i-1} + 1/p_{i+1}`, the Hölder
  exponents `1/p_{i-1}`, `(pᵢ - 2)/pᵢ`, `1/p_{i+1}` add to one; and `x^p ≤ C a x^{p-2} b` with
  `x > 0` gives `x² ≤ C a b`.
* `young_explicit`. Young's inequality with an explicit constant:
  `c Y^{k/(k+1)} (Z²)^{1/(k+1)} ≤ ε Y + (c^{k+1}/(k+1)) (k/((k+1)ε))^k Z²`.
* `energy_bound`. If `Y′ ≤ K e^{-2δτ}` on `(0, T)`, then `Y(T) ≤ Y(0) + K/(2δ)`, a bound
  independent of `T`.
* `kernel_integrable`, `kernel_borderline`. For `p > 3` and `p′ = p/(p-1)`, the radial factor
  `r^{2-2p′}` of `|y - x|^{-2p′}` in polar coordinates on `ℝ³` is integrable near `0`; at
  `p = 3` the exponent is `-1` and integrability fails.
-/

namespace RicciFlow.Analysis.InterpolationOrders

/-- **Discrete maximum principle.** Let `b : ℕ → ℝ` with `b 0 ≤ 0` and `b k ≤ 0`, and suppose the
second difference `2 bᵢ - b_{i-1} - b_{i+1}` is at most `L` for every interior index `0 < i < k`.
Then `bᵢ ≤ i (k - i) L / 2` for all `i ≤ k`. No sign condition on `L` is needed.

Proof: put `dᵢ = bᵢ - i (k - i) L / 2`. The subtracted sequence has second difference exactly
`L`, so `d` has nonpositive second differences: its increments `dᵢ - d_{i-1}` are nondecreasing.
The endpoint hypotheses give `d₀ ≤ 0` and `d_k ≤ 0`. If some `dᵢ > 0`, take the first such index
`j`; then `j > 0` and `d_{j-1} ≤ 0 < d_j`, so every later increment is positive and `d_k > 0`,
a contradiction. -/
theorem discrete_max_principle {k : ℕ} {L : ℝ} {b : ℕ → ℝ} (h0 : b 0 ≤ 0) (hk : b k ≤ 0)
    (hsec : ∀ i, 0 < i → i < k → 2 * b i - b (i - 1) - b (i + 1) ≤ L) :
    ∀ i ≤ k, b i ≤ (i : ℝ) * ((k : ℝ) - i) * L / 2 := by
  classical
  set d : ℕ → ℝ := fun i => b i - (i : ℝ) * ((k : ℝ) - i) * L / 2 with hd
  have hd0 : d 0 ≤ 0 := by simp [hd, h0]
  have hdk : d k ≤ 0 := by simp [hd, hk]
  have hconv : ∀ i, 0 < i → i < k → d i - d (i - 1) ≤ d (i + 1) - d i := by
    intro i hi hik
    have h1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have e : 2 * d i - d (i - 1) - d (i + 1) = 2 * b i - b (i - 1) - b (i + 1) - L := by
      simp only [hd, h1, Nat.cast_add, Nat.cast_one]
      ring
    linarith [hsec i hi hik]
  intro i hi
  by_contra hcon
  have hex : ∃ j, j ≤ k ∧ 0 < d j :=
    ⟨i, hi, by simp only [hd]; linarith [not_le.mp hcon]⟩
  obtain ⟨j₀, ⟨hj₀k, hj₀pos⟩, hmin⟩ :
      ∃ j, (j ≤ k ∧ 0 < d j) ∧ ∀ m < j, ¬ (m ≤ k ∧ 0 < d m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hj₀ne : j₀ ≠ 0 := by
    rintro rfl
    linarith
  have hprev : d (j₀ - 1) ≤ 0 := by
    by_contra h'
    exact hmin (j₀ - 1) (by omega) ⟨by omega, not_le.mp h'⟩
  have hprop : ∀ j, j₀ ≤ j → j ≤ k → 0 < d j ∧ d (j - 1) < d j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => ⟨hj₀pos, by linarith⟩
    | succ j hj ih =>
      intro hjk
      obtain ⟨hpos, hinc⟩ := ih (by omega)
      have hc := hconv j (by omega) (by omega)
      simp only [Nat.add_sub_cancel]
      constructor <;> linarith
  linarith [(hprop k hj₀k le_rfl).1]

/-- **Interpolation between orders.** Let `A₀, …, A_k` be positive and suppose
`Aᵢ² ≤ C A_{i-1} A_{i+1}` for each interior index `0 < i < k`, where `C > 0`. Then for `i ≤ k`,
`Aᵢ ≤ C^{i(k-i)/2} A₀^{1-i/k} A_k^{i/k}` (real powers).

In Hamilton's estimate `Aᵢ` is an integral norm of the `i`-th derivative and the hypothesis is the
integration-by-parts comparison of three consecutive orders; that comparison is not proved here.
The exponent `i(k-i)/2` cannot be lowered: `Aᵢ = C^{i(k-i)/2} A₀^{1-i/k} A_k^{i/k}` satisfies
every hypothesis with equality (not proved here in general; the checks file verifies the case
`k = 2`, `C = 4`, `A = (1, 2, 1)`, where the bound is attained).

Proof: `bᵢ = log Aᵢ - ((1 - i/k) log A₀ + (i/k) log A_k)` vanishes at `i = 0` and `i = k`, and
its second difference equals that of `log Aᵢ`, which is at most `log C` by the hypothesis
(positivity of `A` lets us take logarithms). Apply `discrete_max_principle` with `L = log C` and
exponentiate. When `k = 0` the only index is `i = 0` and the bound reads `A₀ ≤ A₀`. -/
theorem interpolation {k : ℕ} {C : ℝ} (hC : 0 < C) {A : ℕ → ℝ} (hA : ∀ i ≤ k, 0 < A i)
    (h : ∀ i, 0 < i → i < k → A i ^ 2 ≤ C * A (i - 1) * A (i + 1)) :
    ∀ i ≤ k, A i ≤
      C ^ (((i : ℝ) * ((k : ℝ) - i)) / 2) * A 0 ^ (1 - (i : ℝ) / k) * A k ^ ((i : ℝ) / k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set b : ℕ → ℝ := fun i => Real.log (A i) -
      ((1 - (i : ℝ) / k) * Real.log (A 0) + (i : ℝ) / k * Real.log (A k)) with hb
  have hb0 : b 0 ≤ 0 := by simp [hb]
  have hbk : b k ≤ 0 := by simp [hb, hkR.ne']
  have hsec : ∀ i, 0 < i → i < k → 2 * b i - b (i - 1) - b (i + 1) ≤ Real.log C := by
    intro i hi hik
    have hAi := hA i hik.le
    have hAm := hA (i - 1) (by omega)
    have hAp := hA (i + 1) (by omega)
    have hlog := Real.log_le_log (by positivity) (h i hi hik)
    rw [Real.log_pow, Real.log_mul (mul_pos hC hAm).ne' hAp.ne',
      Real.log_mul hC.ne' hAm.ne'] at hlog
    push_cast at hlog
    have h1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have e : 2 * b i - b (i - 1) - b (i + 1) =
        2 * Real.log (A i) - Real.log (A (i - 1)) - Real.log (A (i + 1)) := by
      simp only [hb, h1, Nat.cast_add, Nat.cast_one]
      ring
    linarith
  intro i hi
  have hbi := discrete_max_principle hb0 hbk hsec i hi
  simp only [hb] at hbi
  rw [Real.rpow_def_of_pos hC, Real.rpow_def_of_pos (hA 0 (Nat.zero_le _)),
    Real.rpow_def_of_pos (hA k le_rfl), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_log (hA i hi)]
  apply Real.exp_le_exp.mpr
  linarith

/-- **Degenerate case of the interpolation.** If `A_k = 0` and `Aᵢ² ≤ C A_{i-1} A_{i+1}` for
`0 < i < k`, then `Aᵢ = 0` for every `0 < i ≤ k`. No sign condition on `C` or `A` is needed:
going down from the top, `A_{i+1} = 0` makes the right side zero, so `Aᵢ² ≤ 0`. -/
theorem eq_zero_of_top_eq_zero {k : ℕ} {C : ℝ} {A : ℕ → ℝ} (hk : A k = 0)
    (h : ∀ i, 0 < i → i < k → A i ^ 2 ≤ C * A (i - 1) * A (i + 1)) :
    ∀ i, 0 < i → i ≤ k → A i = 0 := by
  suffices H : ∀ m i, k - i = m → 0 < i → i ≤ k → A i = 0 from
    fun i hi hik => H _ i rfl hi hik
  intro m
  induction m with
  | zero =>
    intro i hm _ hik
    obtain rfl : i = k := by omega
    exact hk
  | succ m ih =>
    intro i hm hi hik
    have hup := ih (i + 1) (by omega) (by omega) (by omega)
    have h2 := h i hi (by omega)
    rw [hup, mul_zero] at h2
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h2 (sq_nonneg _))

/-- **The three Hölder exponents add to one.** If the reciprocals of `p₁, p₂, p₃` are in
arithmetic progression, `2/p₂ = 1/p₁ + 1/p₃`, and `p₂ ≠ 0`, then
`1/p₁ + (p₂ - 2)/p₂ + 1/p₃ = 1`. These are the exponents used to split
`|∇ⁱ Rm|^{pᵢ} = |∇ⁱ Rm|^{pᵢ - 2} · |∇ⁱ Rm|²` against the neighbouring orders in Hölder's
inequality. -/
theorem holder_exponents_sum {p₁ p₂ p₃ : ℝ} (hp : p₂ ≠ 0) (h : 2 / p₂ = 1 / p₁ + 1 / p₃) :
    1 / p₁ + (p₂ - 2) / p₂ + 1 / p₃ = 1 := by
  rw [sub_div, div_self hp, h]
  ring

/-- **Cancelling the middle power.** For `x > 0` and any real `p`, the inequality
`x^p ≤ C a x^{p-2} b` implies `x² ≤ C a b`, since `x^p = x² x^{p-2}` and `x^{p-2} > 0`. This turns
the Hölder step of the neighbouring-orders estimate into the hypothesis of `interpolation`. -/
theorem sq_le_of_rpow_le {p C a b x : ℝ} (hx : 0 < x)
    (h : x ^ p ≤ C * a * x ^ (p - 2) * b) : x ^ 2 ≤ C * a * b := by
  have hpos : 0 < x ^ (p - 2) := Real.rpow_pos_of_pos hx _
  have e : x ^ p = x ^ 2 * x ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  rw [e] at h
  have h' : x ^ 2 * x ^ (p - 2) ≤ (C * a * b) * x ^ (p - 2) := by linarith
  exact le_of_mul_le_mul_right h' hpos

/-- **Young's inequality with an explicit constant.** For `k : ℕ`, `c ≥ 0`, `ε > 0`, `Y ≥ 0` and
real `Z`,
`c Y^{k/(k+1)} (Z²)^{1/(k+1)} ≤ ε Y + (c^{k+1}/(k+1)) (k/((k+1)ε))^k Z²`.

This is the step `Y_k ≤ c Y_{k+1}^{k/(k+1)} ‖Z‖^{2/(k+1)} ≤ ε Y_{k+1} + C_{k,ε} ‖Z‖²` of the
energy argument. Proof: put `λ = ε(k+1)/k` and `μ = k/((k+1)ε)`, so `λ μ = 1`, and apply the
weighted arithmetic-geometric mean inequality with weights `k/(k+1)` and `1/(k+1)` to `λ Y` and
`c^{k+1} μ^k Z²`. For `k = 0` both sides reduce to `c Z²` plus `ε Y ≥ 0` on the right. -/
theorem young_explicit {k : ℕ} {c ε Y Z : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hY : 0 ≤ Y) :
    c * Y ^ ((k : ℝ) / (k + 1)) * (Z ^ 2) ^ ((1 : ℝ) / (k + 1)) ≤
      ε * Y + (c ^ (k + 1) / (k + 1)) * ((k : ℝ) / ((k + 1) * ε)) ^ k * Z ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hεY : 0 ≤ ε * Y := mul_nonneg hε.le hY
    simp
    linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  set μ : ℝ := (k : ℝ) / ((k + 1) * ε) with hμ
  have hμpos : 0 < μ := by positivity
  set lam : ℝ := ε * (k + 1) / k with hlam
  have hlampos : 0 < lam := by positivity
  have hlm : lam * μ = 1 := by
    rw [hlam, hμ]
    field_simp
  have hW : 0 ≤ Z ^ 2 := sq_nonneg Z
  have hw : (k : ℝ) / (k + 1) + 1 / (k + 1) = 1 := by
    rw [← add_div, div_self hk1.ne']
  have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := (k : ℝ) / (k + 1))
    (w₂ := 1 / ((k : ℝ) + 1)) (p₁ := lam * Y) (p₂ := c ^ (k + 1) * μ ^ k * Z ^ 2)
    (by positivity) (by positivity) (by positivity) (by positivity) hw
  have e1 : (lam * Y) ^ ((k : ℝ) / (k + 1)) =
      lam ^ ((k : ℝ) / (k + 1)) * Y ^ ((k : ℝ) / (k + 1)) := Real.mul_rpow hlampos.le hY
  have e2 : (c ^ (k + 1) * μ ^ k * Z ^ 2) ^ (1 / ((k : ℝ) + 1)) =
      (c ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) * (μ ^ k) ^ (1 / ((k : ℝ) + 1)) *
        (Z ^ 2) ^ (1 / ((k : ℝ) + 1)) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ c ^ (k + 1) * μ ^ k) hW,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ c ^ (k + 1)) (by positivity : (0 : ℝ) ≤ μ ^ k)]
  have h1 : (c ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
    push_cast
    rw [mul_one_div_cancel hk1.ne', Real.rpow_one]
  have h2 : (μ ^ k) ^ (1 / ((k : ℝ) + 1)) = μ ^ ((k : ℝ) / (k + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμpos.le]
    congr 1
    ring
  have h3 : lam ^ ((k : ℝ) / (k + 1)) * μ ^ ((k : ℝ) / (k + 1)) = 1 := by
    rw [← Real.mul_rpow hlampos.le hμpos.le, hlm, Real.one_rpow]
  have hL : (lam * Y) ^ ((k : ℝ) / (k + 1)) * (c ^ (k + 1) * μ ^ k * Z ^ 2) ^ (1 / ((k : ℝ) + 1))
      = c * Y ^ ((k : ℝ) / (k + 1)) * (Z ^ 2) ^ ((1 : ℝ) / (k + 1)) := by
    rw [e1, e2, h1, h2]
    calc _ = (lam ^ ((k : ℝ) / (k + 1)) * μ ^ ((k : ℝ) / (k + 1))) *
          (c * Y ^ ((k : ℝ) / (k + 1)) * (Z ^ 2) ^ (1 / ((k : ℝ) + 1))) := by ring
      _ = _ := by rw [h3, one_mul]
  have hR : (k : ℝ) / (k + 1) * (lam * Y) + 1 / ((k : ℝ) + 1) * (c ^ (k + 1) * μ ^ k * Z ^ 2)
      = ε * Y + (c ^ (k + 1) / (k + 1)) * μ ^ k * Z ^ 2 := by
    rw [hlam]
    field_simp
  rw [← hL, ← hR]
  exact amgm

/-- **A time-integrable right side gives a uniform bound.** Let `Y : ℝ → ℝ` be continuous on
`[0, T]` (with `T ≥ 0`) and differentiable on `(0, T)`, with `Y′(τ) ≤ K e^{-2δτ}` there, where
`δ > 0` and `K ≥ 0`. Then `Y(T) ≤ Y(0) + K/(2δ)`; the bound does not depend on `T`.

Proof: `G(τ) = Y(τ) + (K/(2δ)) e^{-2δτ}` has `G′ = Y′ - K e^{-2δτ} ≤ 0`, so `G(T) ≤ G(0)`; drop
the nonnegative term `(K/(2δ)) e^{-2δT}` (this uses `K ≥ 0`). -/
theorem energy_bound {Y : ℝ → ℝ} {T δ K : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hc : ContinuousOn Y (Set.Icc 0 T)) (hd : ∀ τ ∈ Set.Ioo 0 T, DifferentiableAt ℝ Y τ)
    (hY : ∀ τ ∈ Set.Ioo 0 T, deriv Y τ ≤ K * Real.exp (-2 * δ * τ)) :
    Y T ≤ Y 0 + K / (2 * δ) := by
  have h2δ : (2 * δ) ≠ 0 := by positivity
  have hE : ∀ τ, HasDerivAt (fun τ => K / (2 * δ) * Real.exp (-2 * δ * τ))
      (K / (2 * δ) * (Real.exp (-2 * δ * τ) * (-2 * δ))) τ := by
    intro τ
    have h1 := (hasDerivAt_id' (x := τ)).const_mul (-2 * δ)
    rw [mul_one] at h1
    exact h1.exp.const_mul (K / (2 * δ))
  have hanti : AntitoneOn (fun τ => Y τ + K / (2 * δ) * Real.exp (-2 * δ * τ))
      (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact hc.add (by fun_prop)
    · intro τ hτ
      rw [interior_Icc] at hτ
      exact ((hd τ hτ).hasDerivAt.add (hE τ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hG : HasDerivAt (fun τ => Y τ + K / (2 * δ) * Real.exp (-2 * δ * τ))
          (deriv Y τ + K / (2 * δ) * (Real.exp (-2 * δ * τ) * (-2 * δ))) τ :=
        (hd τ hτ).hasDerivAt.add (hE τ)
      rw [hG.deriv]
      have hcancel : K / (2 * δ) * (2 * δ) = K := div_mul_cancel₀ K h2δ
      have e : K / (2 * δ) * (Real.exp (-2 * δ * τ) * (-2 * δ)) =
          -(K * Real.exp (-2 * δ * τ)) := by
        linear_combination (-Real.exp (-2 * δ * τ)) * hcancel
      linarith [hY τ hτ]
  have h := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have : 0 ≤ K / (2 * δ) * Real.exp (-2 * δ * T) := by positivity
  linarith

/-- **Integrability of the kernel for `p > 3`.** Let `p > 3` and let `p′ = p/(p-1)` be the dual
exponent. Then `p′ < 3/2`, the exponent `2 - 2p′` exceeds `-1`, and `r ↦ r^{2-2p′}` is interval
integrable on `[0, L]` (any real `L`). In `ℝ³`, `r^{2-2p′} = r² · r^{-2p′}` is the radial factor of
`|y - x|^{-2p′}` in polar coordinates, so this is the integrability of the kernel `|y - x|^{-2}`
in `L^{p′}` near the diagonal used in the scalar supremum estimate; the polar-coordinate
reduction itself is not proved here. -/
theorem kernel_integrable {p : ℝ} (hp : 3 < p) (L : ℝ) :
    p / (p - 1) < 3 / 2 ∧ -1 < 2 - 2 * (p / (p - 1)) ∧
      IntervalIntegrable (fun r : ℝ => r ^ (2 - 2 * (p / (p - 1)))) MeasureTheory.volume 0 L := by
  have hp1 : 0 < p - 1 := by linarith
  have h1 : p / (p - 1) < 3 / 2 := by
    rw [div_lt_div_iff₀ hp1 (by norm_num)]
    linarith
  exact ⟨h1, by linarith, intervalIntegral.intervalIntegrable_rpow' (by linarith)⟩

/-- **The borderline `p = 3`.** For `p = 3` the dual exponent is `3/2`, the radial exponent
`2 - 2 · 3/2` equals `-1`, and `r ↦ r^{-1}` is not interval integrable on `[0, L]` for any
`L ≠ 0`. So `p > 3` in `kernel_integrable` cannot be relaxed to `p ≥ 3`. -/
theorem kernel_borderline {L : ℝ} (hL : L ≠ 0) :
    2 - 2 * ((3 : ℝ) / (3 - 1)) = -1 ∧
      ¬ IntervalIntegrable (fun r : ℝ => r ^ (2 - 2 * ((3 : ℝ) / (3 - 1))))
        MeasureTheory.volume 0 L := by
  have e : 2 - 2 * ((3 : ℝ) / (3 - 1)) = -1 := by norm_num
  refine ⟨e, ?_⟩
  rw [e]
  simp only [Real.rpow_neg_one]
  rw [intervalIntegrable_inv_iff]
  rintro (h | h)
  · exact hL h.symm
  · exact h Set.left_mem_uIcc

end RicciFlow.Analysis.InterpolationOrders
