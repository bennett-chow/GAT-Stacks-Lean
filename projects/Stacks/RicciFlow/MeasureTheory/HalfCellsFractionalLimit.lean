/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Half cells: a limit of integral currents with density one half

Source: Geometric Measure Theory, Chapter 6, §5, "Integer multiplicity and integral currents",
`geometric-measure-theory/integer.html`: the section `#example` with its figure `#half-cells`, the
paragraph `#limit`, the boxed statement `#half` ("A fractional weak limit") and its proof `#proof`.

Fix an integer `N ≥ 1` and the half width `h = 1 / (2N)`. Divide `[0, 1]` into the `N` cells
`[k/N, (k+1)/N]`, `k = 0, …, N - 1`, and keep the left half `[k/N, k/N + h]` of each, oriented
to the right. The resulting one-current `T_N` acts on a one-form `f dx` by
`T_N(f dx) = ∑_{k<N} ∫_{k/N}^{k/N+h} f(x) dx`; here it is the real number `halfCells N f`.

What this file proves, for `N ≥ 1`:

* exact values: `T_N(1) = 1/2` and `T_N(x) = 1/4 - 1/(8N)` (`halfCells_one`, `halfCells_id`);
* the translation identity: for continuous `f`, splitting `[0, 1]` into the `2N` half cells and
  substituting `y = x + h` on the right halves,
  `∫_0^1 f = ∑_k (∫_{k/N}^{k/N+h} f(x) dx + ∫_{k/N}^{k/N+h} f(x + h) dx)`, hence
  `T_N(f) - (1/2) ∫_0^1 f = (1/2) ∑_k ∫_{k/N}^{k/N+h} (f(x) - f(x + h)) dx`
  (`integral_unit_eq_sum_halves`, `halfCells_sub_half_integral`);
* the rate: if `f` is differentiable on `ℝ` with `|f'(x)| ≤ L` for every real `x`, then
  `|T_N(f) - (1/2) ∫_0^1 f| ≤ L / (8N)`, and consequently `T_N(f) → (1/2) ∫_0^1 f` as
  `N → ∞` (`abs_halfCells_sub_le`, `tendsto_halfCells`). The mean value theorem bounds the
  integrand by `L h`, each half has length `h`, and `(1/2) · N · h · L h = L / (8N)`.
  For `f(x) = x` (`L = 1`) the error is exactly `-1/(8N)` by `halfCells_id` and
  `∫_0^1 x dx = 1/2`, so the rate is attained (this two-line computation is in the checks
  file, not a declaration here).
* the boundary: for a `C¹` function `g`, `T_N(g' dx) = ∑_k (g(k/N + h) - g(k/N))`
  (`halfCells_deriv`), so `∂T_N = ∑_k (δ_{k/N+h} - δ_{k/N})`; its `2N` atoms are pairwise
  distinct (`boundaryPoint_injective`, `card_image_boundaryPoint`), which is why the boundary
  mass is `2N`. (The identification of the boundary mass with the number of atoms, each of
  coefficient `±1`, is the standard mass of a finite sum of point masses; not proved here.)
* the limit: `(1/2)` Lebesgue measure on `[0, 1]`, `limitMass`, represents the limit functional,
  `∫ f d(limitMass) = (1/2) ∫_0^1 f` (`integral_limitMass`); for every ball
  `B_r(x) ⊆ [0, 1]` with `r > 0` it gives `limitMass(B_r(x)) / (2r) = 1/2`
  (`limitMass_ball_density`), and `1/2` is not an integer (`half_not_mem_range_intCast`).

Not proved here: that `limitMass` is the mass measure of the limit current in the sense of
currents, that the limit is a normal current with boundary `(δ₁ - δ₀)/2`, and the conclusion
that it is not integer rectifiable (this uses the density characterization of the multiplicity
quoted on the page). The convergence statement here is for test functions with a global
derivative bound; that a smooth compactly supported test has such a bound is standard and not
proved here.
-/

namespace RicciFlow.MeasureTheory.HalfCellsFractionalLimit

open _root_.MeasureTheory

/-- The half width `h = 1 / (2N)`: each cell `[k/N, (k+1)/N]` has length `1/N = 2h`, and we keep
its left half `[k/N, k/N + h]`. For `N = 0` the formula gives the junk value `0`. -/
noncomputable def halfWidth (N : ℕ) : ℝ := 1 / (2 * (N : ℝ))

/-- The half-cell current `T_N` evaluated on the one-form `f dx`:
`T_N(f dx) = ∑_{k<N} ∫_{k/N}^{k/N+h} f(x) dx` with `h = halfWidth N = 1/(2N)`.
Each kept half is oriented to the right, so every interval integral is taken from left to
right. -/
noncomputable def halfCells (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, ∫ x in ((k : ℝ) / N)..((k : ℝ) / N + halfWidth N), f x

/-- The atoms of the boundary `∂T_N = ∑_k (δ_{k/N+h} - δ_{k/N})`: the left copy `inl k` is the
initial endpoint `k/N` (coefficient `-1`), the right copy `inr k` is the final endpoint
`k/N + h` (coefficient `+1`), for `k < N`. -/
noncomputable def boundaryPoint (N : ℕ) : Fin N ⊕ Fin N → ℝ
  | Sum.inl k => ((k : ℕ) : ℝ) / N
  | Sum.inr k => ((k : ℕ) : ℝ) / N + halfWidth N

/-- One half of Lebesgue measure on `[0, 1]`: the measure representing the weak limit of the
half-cell currents (see `integral_limitMass`). -/
noncomputable def limitMass : Measure ℝ :=
  (1 / 2 : ENNReal) • volume.restrict (Set.Icc 0 1)

/-- For `N ≥ 1`, `N · h = 1/2`: the kept halves have total length one half. -/
theorem natCast_mul_halfWidth {N : ℕ} (hN : 0 < N) : (N : ℝ) * halfWidth N = 1 / 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [halfWidth]
  field_simp

/-- Gauss's sum in `ℝ`: `2 ∑_{k<M} k = M (M - 1)`. -/
theorem sum_range_natCast_mul_two (M : ℕ) :
    (∑ k ∈ Finset.range M, (k : ℝ)) * 2 = M * (M - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

/-- The constant test: for `N ≥ 1`, `T_N(1 dx) = N · h = 1/2`, independent of `N`.
(For `N = 0` the sum is empty and the value is `0`, so `0 < N` is needed.) -/
theorem halfCells_one {N : ℕ} (hN : 0 < N) : halfCells N (fun _ => 1) = 1 / 2 := by
  unfold halfCells
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, natCast_mul_halfWidth hN]

/-- The linear test: for `N ≥ 1`, `T_N(x dx) = 1/4 - 1/(8N)`. Each half contributes
`((k/N + h)² - (k/N)²)/2 = (k/N) h + h²/2`; summing with `∑_{k<N} k = N(N-1)/2` and
`h = 1/(2N)` gives `(N - 1)/(4N) + 1/(8N) = 1/4 - 1/(8N)`. -/
theorem halfCells_id {N : ℕ} (hN : 0 < N) :
    halfCells N (fun x => x) = 1 / 4 - 1 / (8 * (N : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ k : ℕ, (∫ x in ((k : ℝ) / N)..((k : ℝ) / N + halfWidth N), x) =
      (k : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) + 1 / (8 * (N : ℝ) ^ 2) := by
    intro k
    rw [integral_id, halfWidth]
    field_simp
    ring
  have hS : (∑ k ∈ Finset.range N, (k : ℝ)) = N * (N - 1) / 2 := by
    linarith [sum_range_natCast_mul_two N]
  unfold halfCells
  simp only [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, hS]
  field_simp
  ring

/-- Splitting `[0, 1]` into the `2N` half cells: for continuous `f` and `N ≥ 1`,
`∫_0^1 f = ∑_{k<N} (∫_{k/N}^{k/N+h} f(x) dx + ∫_{k/N}^{k/N+h} f(x + h) dx)`.
The second integral is the right half `[k/N + h, (k+1)/N]` after the substitution
`y = x + h`. Continuity of `f` gives the interval integrability used to add adjacent
intervals; `0 < N` gives `(k + 1)/N = k/N + 2h` and `N/N = 1`. -/
theorem integral_unit_eq_sum_halves {N : ℕ} {f : ℝ → ℝ} (hf : Continuous f) (hN : 0 < N) :
    (∫ x in (0 : ℝ)..1, f x) =
      ∑ k ∈ Finset.range N,
        ((∫ x in (k / N : ℝ)..(k / N + halfWidth N), f x) +
          ∫ x in (k / N : ℝ)..(k / N + halfWidth N), f (x + halfWidth N)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hstep : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / N = (k : ℝ) / N + halfWidth N + halfWidth N := by
    intro k
    rw [halfWidth]
    push_cast
    field_simp
    ring
  have key : ∀ M : ℕ, (∫ x in (0 : ℝ)..((M : ℝ) / N), f x) =
      ∑ k ∈ Finset.range M,
        ((∫ x in (k / N : ℝ)..(k / N + halfWidth N), f x) +
          ∫ x in (k / N : ℝ)..(k / N + halfWidth N), f (x + halfWidth N)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih, intervalIntegral.integral_comp_add_right, hstep,
        ← add_assoc, intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have := key N
  rwa [div_self hN'] at this

/-- The translation identity of the page: for continuous `f` and `N ≥ 1`,
`T_N(f) - (1/2) ∫_0^1 f = (1/2) ∑_{k<N} ∫_{k/N}^{k/N+h} (f(x) - f(x + h)) dx`,
that is, `(1/2) ∫_{E_N} (f(x) - f(x + h)) dx` with `E_N` the union of the left halves. -/
theorem halfCells_sub_half_integral {N : ℕ} {f : ℝ → ℝ} (hf : Continuous f) (hN : 0 < N) :
    halfCells N f - (1 / 2) * (∫ x in (0 : ℝ)..1, f x) =
      (1 / 2) * ∑ k ∈ Finset.range N,
        ∫ x in (k / N : ℝ)..(k / N + halfWidth N), (f x - f (x + halfWidth N)) := by
  have hg : Continuous fun x => f (x + halfWidth N) := hf.comp (continuous_id.add continuous_const)
  rw [integral_unit_eq_sum_halves hf hN, halfCells]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

/-- The rate of weak convergence: if `f : ℝ → ℝ` is differentiable with `|f'(x)| ≤ L` for every
real `x`, and `N ≥ 1`, then `|T_N(f) - (1/2) ∫_0^1 f| ≤ L / (8N)`.
By the mean value theorem `|f(x) - f(x + h)| ≤ L h`; each of the `N` halves has length `h`;
with the factor `1/2` of the translation identity the total is `(1/2) N h (L h) = L/(8N)`.
For `f(x) = x`, `L = 1`, `halfCells_id` shows that the error is exactly `-1/(8N)`. -/
theorem abs_halfCells_sub_le {N : ℕ} {f : ℝ → ℝ} {L : ℝ} (hf : Differentiable ℝ f)
    (hL : ∀ x, |deriv f x| ≤ L) (hN : 0 < N) :
    |halfCells N f - (1 / 2) * (∫ x in (0 : ℝ)..1, f x)| ≤ L / (8 * (N : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hh : 0 < halfWidth N := by
    rw [halfWidth]
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  have hpt : ∀ x, |f x - f (x + halfWidth N)| ≤ L * halfWidth N := by
    intro x
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.univ)
      (fun y _ => (hf y)) (fun y _ => by rw [Real.norm_eq_abs]; exact hL y) convex_univ
      (Set.mem_univ (x + halfWidth N)) (Set.mem_univ x)
    have e : x - (x + halfWidth N) = -halfWidth N := by ring
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, e, abs_neg, abs_of_pos hh] at this
  have hk : ∀ k : ℕ, |∫ x in ((k : ℝ) / N)..((k : ℝ) / N + halfWidth N),
      (f x - f (x + halfWidth N))| ≤ L * halfWidth N * halfWidth N := by
    intro k
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (k : ℝ) / N) (b := (k : ℝ) / N + halfWidth N)
      (f := fun x => f x - f (x + halfWidth N)) (C := L * halfWidth N)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hpt x)
    rwa [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh] at this
  rw [halfCells_sub_half_integral hf.continuous hN, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2) * |∑ k ∈ Finset.range N,
          ∫ x in (k / N : ℝ)..(k / N + halfWidth N), (f x - f (x + halfWidth N))|
      ≤ (1 / 2) * ∑ k ∈ Finset.range N, L * halfWidth N * halfWidth N := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hk k)
    _ = L / (8 * (N : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, halfWidth]
        field_simp
        ring

/-- Weak convergence to one half of the interval: if `f` is differentiable with
`|f'(x)| ≤ L` for every real `x`, then `T_N(f) → (1/2) ∫_0^1 f` as `N → ∞`
(from `abs_halfCells_sub_le` for `N ≥ 1`, since `L/(8N) → 0`). -/
theorem tendsto_halfCells {f : ℝ → ℝ} {L : ℝ} (hf : Differentiable ℝ f)
    (hL : ∀ x, |deriv f x| ≤ L) :
    Filter.Tendsto (fun N => halfCells N f) Filter.atTop
      (nhds ((1 / 2) * (∫ x in (0 : ℝ)..1, f x))) := by
  have hlim : Filter.Tendsto (fun N : ℕ => L / 8 / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (L / 8)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  rw [Real.dist_eq, div_div]
  exact abs_halfCells_sub_le hf hL hN

/-- The boundary of `T_N` tested on a `C¹` function `g`: `∂T_N(g) = T_N(g' dx) =
∑_{k<N} (g(k/N + h) - g(k/N))`, by the fundamental theorem of calculus on each half.
So `∂T_N = ∑_k (δ_{k/N+h} - δ_{k/N})`. -/
theorem halfCells_deriv {N : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    halfCells N (deriv g) =
      ∑ k ∈ Finset.range N, (g (k / N + halfWidth N) - g (k / N)) := by
  unfold halfCells
  refine Finset.sum_congr rfl fun k _ => ?_
  exact intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hg.differentiable one_ne_zero).differentiableAt)
    ((hg.continuous_deriv le_rfl).intervalIntegrable _ _)

/-- The `2N` boundary atoms `k/N` and `k/N + h` (`k < N`) are pairwise distinct: multiplied by
`2N` they become the distinct integers `2k` and `2k + 1`. -/
theorem boundaryPoint_injective (N : ℕ) : Function.Injective (boundaryPoint N) := by
  intro x y hxy
  have hN : 0 < N := by
    cases x with
    | inl k => exact Nat.zero_lt_of_lt k.isLt
    | inr k => exact Nat.zero_lt_of_lt k.isLt
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let code : Fin N ⊕ Fin N → ℕ := Sum.elim (fun k => 2 * (k : ℕ)) (fun k => 2 * (k : ℕ) + 1)
  have hcode : ∀ z, boundaryPoint N z * (2 * N) = (code z : ℝ) := by
    intro z
    cases z with
    | inl k =>
      simp only [boundaryPoint, code, Sum.elim_inl]
      push_cast
      field_simp
    | inr k =>
      simp only [boundaryPoint, code, Sum.elim_inr, halfWidth]
      push_cast
      field_simp
  have hc : code x = code y := by
    have h2 := congrArg (· * (2 * (N : ℝ))) hxy
    simp only [hcode] at h2
    exact_mod_cast h2
  cases x <;> cases y <;> simp [code, Fin.ext_iff] at hc ⊢ <;> omega

/-- The boundary `∂T_N` has exactly `2N` distinct atoms. Each has coefficient `±1`, so its mass
is `2N`, which diverges while `M(T_N) = 1/2` stays bounded (these two mass identifications are
not proved here; this theorem only counts the atoms). -/
theorem card_image_boundaryPoint (N : ℕ) :
    (Finset.univ.image (boundaryPoint N)).card = 2 * N := by
  rw [Finset.card_image_of_injective _ (boundaryPoint_injective N), Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, two_mul]

/-- The limit functional is integration against `limitMass`, one half of Lebesgue measure on
`[0, 1]`: `∫ f d(limitMass) = (1/2) ∫_0^1 f` for every `f : ℝ → ℝ` (both sides use the Bochner
convention, so they are `0` together when `f` is not integrable on `[0, 1]`). -/
theorem integral_limitMass (f : ℝ → ℝ) :
    (∫ x, f x ∂limitMass) = (1 / 2) * (∫ x in (0 : ℝ)..1, f x) := by
  rw [limitMass, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]

/-- Density one half: for every ball `B_r(x) ⊆ [0, 1]` with `r > 0`, the limit mass measure
gives `limitMass(B_r(x)) = (1/2)(2r)`, so `limitMass(B_r(x)) / (2r) = 1/2`. -/
theorem limitMass_ball_density {x r : ℝ} (hr : 0 < r) (hsub : Metric.ball x r ⊆ Set.Icc 0 1) :
    (limitMass (Metric.ball x r)).toReal / (2 * r) = 1 / 2 := by
  rw [limitMass, Measure.smul_apply, Measure.restrict_apply measurableSet_ball,
    Set.inter_eq_left.mpr hsub, Real.volume_ball, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, mul_div_assoc, div_self (by positivity), mul_one]

/-- The density `1/2` is not an integer, so the limit cannot carry an integer multiplicity. -/
theorem half_not_mem_range_intCast : (1 / 2 : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨n, hn⟩
  have h1 : (0 : ℝ) < n := by rw [hn]; norm_num
  have h2 : (n : ℝ) < 1 := by rw [hn]; norm_num
  have h1' : 0 < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  omega

end RicciFlow.MeasureTheory.HalfCellsFractionalLimit
