/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The one-variable and finite steps behind the second-moment sampling constant

Source: *What does a second moment buy?*,
`/threetheorems/metric-geometry/metric-measure-spaces/sampling-moments.html`
(sections `#maximum`, `#sharp`, `#metrics`, `#cost`, `#limit`, `#moments`, `#holder`,
`#classical`).

The page bounds the expected maximum of `N` independent copies of a random variable `W`
by `C_N ‖W‖₂`, where `C_N = N / √(2N - 1)`. Writing `f` for the quantile function of `W`
and `M` for the maximum of `N` independent uniform draws on `[0, 1]`, the page shows
`E max_j W_j = ∫₀¹ f(u) N u^(N-1) du`. This file checks the analytic and finite steps
of that argument. It does **not** formalize random variables, quantile functions, the
quantile representation itself, couplings or the metric inequality `c(π) ≤ R_N + C_N L₂`;
those are not proved here.

What is proved, for a natural number `N ≥ 1`:

* `integral_rank_sq`, `integral_rank_mul_density`: `∫₀¹ u^(2N-2) du = 1/(2N-1)` and
  `∫₀¹ u^(N-1) · N u^(N-1) du = N/(2N-1)`. For a uniform `U` on `[0, 1]` the first is
  `E (U^(N-1))²`; with `M` as above the second is `E M^(N-1)` once one knows that `M` has
  density `N u^(N-1)`. `hasDerivAt_max_cdf` records only that `N u^(N-1)` is the
  derivative of `u ↦ u^N`, the distribution function of `M` on `[0, 1]` (that `M` has
  this distribution function is not proved here).
* `sharp_ratio`: `(N/(2(2N-1))) / √(1/(4(2N-1))) = N/√(2N-1)`, the ratio of the two limits
  `1 - R_N → N/(2(2N-1))` and `L₂² → 1/(4(2N-1))` on the page (the limits themselves are
  not proved here).
* `max_quantile_le_holder`: for `1 < r`, `r' = r/(r-1)` and `g ∈ L^r(0, 1]`,
  `∫₀¹ g(u) N u^(N-1) du ≤ N (1 + r'(N-1))^(-1/r') (∫₀¹ |g|^r)^(1/r)`, which is the Hölder
  step with the constant `C_{N,r}`; `max_quantile_le_two` is the case `r = 2`, with
  constant `C_N = N/√(2N-1)`. Here `g` is any real function in `L^r`; applied to the
  quantile function it gives the scalar maximum bound, but that application is not
  proved here.
* `exponent_bookkeeping`: with `α = (N-1)/(r-1)`, `1 + rα = N + α = 1 + r'(N-1)`.
* `one_add_sq_div_eq`, `plane_cauchy_schwarz`, `hartley_david_gumbel_le`: for all reals
  `m, s`, `m + s (N-1)/√(2N-1) ≤ √(m² + s²) √(1 + (N-1)²/(2N-1)) = C_N √(m² + s²)`.
  This is the plane Cauchy–Schwarz step that turns the Hartley–David–Gumbel bound into
  the constant `C_N`; the Hartley–David–Gumbel bound itself is not proved here.
* The rank metrics. For labels `i, j` in `ZMod m`, `rank m i j = ((i + j) mod m)/m`
  lies in `[0, 1)` (`rank_mem`), and for fixed `i` the map `j ↦ i + j` permutes the
  ranks (`sum_rank_perm`). The function `dX m N i j`, equal to `0` on the diagonal and to
  `1 - ½ (rank m i j)^(N-1)` off it, is symmetric, vanishes exactly on the diagonal, takes
  off-diagonal values in `[1/2, 1]`, and satisfies the triangle inequality. The two-copy
  function `dY` on `ZMod m × Bool` (distance `2` between the two copies of a label, `1`
  between different labels) satisfies the triangle inequality.
* `crossing_cost`: in any pseudometric space, if `dist p q = 2` then
  `(dist z p + dist z q)/2 ≥ 1` for every `z`. This is the step giving crossing cost at
  least one for the uniform copy; the equality `c(π) = 1` is not proved here.
-/

namespace RicciFlow.MeasureTheory.SamplingMomentsConstant

open _root_.MeasureTheory

/-- The rank integral `∫₀¹ u^(2N-2) du = 1/(2N-1)` for `N ≥ 1`. The hypothesis `N ≥ 1`
makes the natural-number exponent `2N - 2` equal to `2N - 2` in the integers, so that
`(2N - 2) + 1 = 2N - 1`. -/
theorem integral_rank_sq (N : ℕ) (hN : 1 ≤ N) :
    (∫ u in (0:ℝ)..1, u ^ (2 * N - 2)) = 1 / (2 * (N : ℝ) - 1) := by
  have h : ((2 * N - 2 : ℕ) : ℝ) + 1 = 2 * (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [integral_pow, h]
  simp

/-- `∫₀¹ u^(N-1) · N u^(N-1) du = N/(2N-1)` for `N ≥ 1`. The page reads this integral as
`E M^(N-1)`, where `M` is the maximum of `N` independent uniform draws on `[0, 1]` with
density `N u^(N-1)`, and uses it for the limit `1 - R_N → ½ E M^(N-1) = N/(2(2N-1))`;
that probabilistic reading and the limit are not proved here. -/
theorem integral_rank_mul_density (N : ℕ) (hN : 1 ≤ N) :
    (∫ u in (0:ℝ)..1, u ^ (N - 1) * ((N : ℝ) * u ^ (N - 1))) =
      N / (2 * (N : ℝ) - 1) := by
  have h : (fun u : ℝ => u ^ (N - 1) * ((N : ℝ) * u ^ (N - 1))) =
      fun u => (N : ℝ) * u ^ (2 * N - 2) := by
    funext u
    rw [show 2 * N - 2 = (N - 1) + (N - 1) by omega, pow_add]
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_rank_sq N hN]
  ring

/-- The function `u ↦ u^N` has derivative `N u^(N-1)`. On the page `u^N` is the
distribution function of the maximum of `N` independent uniform draws, so `N u^(N-1)` is
the density used in the quantile representation (that identification is not proved
here). -/
theorem hasDerivAt_max_cdf (N : ℕ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => v ^ N) ((N : ℝ) * u ^ (N - 1)) u :=
  hasDerivAt_pow N u

/-- For `a > 0`: `(x/(2a)) / √(1/(4a)) = x/√a`. -/
private lemma ratio_aux (x a : ℝ) (ha : 0 < a) :
    (x / (2 * a)) / Real.sqrt (1 / (4 * a)) = x / Real.sqrt a := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ a = s ^ 2 :=
    ⟨Real.sqrt a, Real.sqrt_pos.mpr ha, (Real.sq_sqrt ha.le).symm⟩
  have h1 : Real.sqrt (1 / (4 * s ^ 2)) = 1 / (2 * s) := by
    rw [show (1 : ℝ) / (4 * s ^ 2) = (1 / (2 * s)) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hs' : s ≠ 0 := hs.ne'
  rw [h1, Real.sqrt_sq hs.le]
  field_simp

/-- The sharp ratio. The page's limits `1 - R_N → N/(2(2N-1))` and
`L₂² → 1/(4(2N-1))` (not proved here) have ratio
`(N/(2(2N-1))) / √(1/(4(2N-1))) = N/√(2N-1) = C_N`. The hypothesis `N ≥ 1` gives
`2N - 1 > 0`. -/
theorem sharp_ratio (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) / (2 * (2 * N - 1))) / Real.sqrt (1 / (4 * (2 * (N : ℝ) - 1))) =
      N / Real.sqrt (2 * (N : ℝ) - 1) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact ratio_aux N (2 * N - 1) (by linarith)

/-- The Hölder step with exponent `r`. Let `1 < r`, `r' = r/(r-1)` the conjugate exponent,
and `g` a real function in `L^r` on `(0, 1]`. Then
`∫₀¹ g(u) N u^(N-1) du ≤ C_{N,r} (∫₀¹ |g|^r)^(1/r)` with
`C_{N,r} = N/(1 + r'(N-1))^(1/r')`. The proof bounds `g` by `|g|`, applies Hölder with
exponents `r, r'` on `(0, 1]` (the density `N u^(N-1)` is nonnegative and bounded by `N`
there, hence in `L^{r'}`), and evaluates `∫₀¹ (N u^(N-1))^{r'} = N^{r'}/(1 + r'(N-1))`.
The hypothesis `N ≥ 1` makes the natural exponent `N - 1` equal to the real `N - 1`. -/
theorem max_quantile_le_holder (N : ℕ) (hN : 1 ≤ N) {r : ℝ} (hr : 1 < r) (g : ℝ → ℝ)
    (hg : MeasureTheory.MemLp g (ENNReal.ofReal r)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ u in (0:ℝ)..1, g u * ((N : ℝ) * u ^ (N - 1))) ≤
      N / (1 + r / (r - 1) * ((N : ℝ) - 1)) ^ (1 / (r / (r - 1))) *
        (∫ u in (0:ℝ)..1, |g u| ^ r) ^ (1 / r) := by
  have hpq : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr
  have hq1 : 1 < r / (r - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set q := r / (r - 1) with hq
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) 1) := measurableSet_Ioc
  have h_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ (N : ℝ) * u ^ (N - 1) := fun u hu =>
    mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hu.1.le _)
  -- Step 1: replace `g` by `|g|`.
  have step1 : (∫ u in (0:ℝ)..1, g u * ((N : ℝ) * u ^ (N - 1))) ≤
      ∫ u in Set.Ioc (0 : ℝ) 1, |g u| * ((N : ℝ) * u ^ (N - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans_eq ?_)
    refine setIntegral_congr_fun hmeas fun u hu => ?_
    rw [abs_mul, abs_of_nonneg (h_nonneg u hu)]
  -- Step 2: Hölder with exponents `r` and `q = r'`.
  have hgabs : MemLp (fun u => |g u|) (ENNReal.ofReal r)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := hg.norm
  have hhLp : MemLp (fun u : ℝ => (N : ℝ) * u ^ (N - 1)) (ENNReal.ofReal q)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound (continuous_const.mul (continuous_pow _)).aestronglyMeasurable
      N ?_
    refine (ae_restrict_iff' hmeas).mpr (ae_of_all _ fun u hu => ?_)
    rw [Real.norm_of_nonneg (h_nonneg u hu)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg N) (pow_le_one₀ hu.1.le hu.2)
  have step2 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun u => abs_nonneg (g u))
    ((ae_restrict_iff' hmeas).mpr (ae_of_all _ h_nonneg)) hgabs hhLp
  -- Step 3: the integral of the density to the power `q`.
  have hexp : (0 : ℝ) ≤ ((N : ℝ) - 1) * q := mul_nonneg (by linarith) (by linarith)
  have step3 : (∫ u in Set.Ioc (0 : ℝ) 1, ((N : ℝ) * u ^ (N - 1)) ^ q) =
      (N : ℝ) ^ q / (1 + q * ((N : ℝ) - 1)) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : Set.EqOn (fun u : ℝ => ((N : ℝ) * u ^ (N - 1)) ^ q)
        (fun u => (N : ℝ) ^ q * u ^ (((N : ℝ) - 1) * q)) (Set.uIcc (0 : ℝ) 1) := by
      intro u hu
      have hu0 : 0 ≤ u := by
        rw [Set.uIcc_of_le zero_le_one] at hu
        exact hu.1
      simp only
      rw [Real.mul_rpow (Nat.cast_nonneg N) (pow_nonneg hu0 _), Real.rpow_mul hu0,
        ← Real.rpow_natCast u (N - 1), Nat.cast_sub hN, Nat.cast_one]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (ne_of_gt (by linarith)), sub_zero]
    ring
  -- Step 4: simplify the `1/q` power.
  have hA : 0 ≤ 1 + q * ((N : ℝ) - 1) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ q) (by linarith : (0 : ℝ) ≤ (N : ℝ) - 1)
    linarith
  have step4 : ((N : ℝ) ^ q / (1 + q * ((N : ℝ) - 1))) ^ (1 / q) =
      N / (1 + q * ((N : ℝ) - 1)) ^ (1 / q) := by
    rw [Real.div_rpow (by positivity) hA, one_div,
      Real.rpow_rpow_inv (Nat.cast_nonneg N) (ne_of_gt (by linarith))]
  calc (∫ u in (0:ℝ)..1, g u * ((N : ℝ) * u ^ (N - 1)))
      ≤ ∫ u in Set.Ioc (0 : ℝ) 1, |g u| * ((N : ℝ) * u ^ (N - 1)) := step1
    _ ≤ (∫ u in Set.Ioc (0 : ℝ) 1, |g u| ^ r) ^ (1 / r) *
          (∫ u in Set.Ioc (0 : ℝ) 1, ((N : ℝ) * u ^ (N - 1)) ^ q) ^ (1 / q) := step2
    _ = _ := by
      rw [step3, step4, intervalIntegral.integral_of_le zero_le_one]
      ring

/-- The Hölder step with `r = 2`, which is Cauchy–Schwarz: for `g` in `L²(0, 1]`,
`∫₀¹ g(u) N u^(N-1) du ≤ (N/√(2N-1)) (∫₀¹ g²)^(1/2)`. The constant is
`C_N = N/√(2N-1) = C_{N,2}`, since `1 + 2(N-1) = 2N - 1`. -/
theorem max_quantile_le_two (N : ℕ) (hN : 1 ≤ N) (g : ℝ → ℝ)
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ u in (0:ℝ)..1, g u * ((N : ℝ) * u ^ (N - 1))) ≤
      N / Real.sqrt (2 * (N : ℝ) - 1) * Real.sqrt (∫ u in (0:ℝ)..1, g u ^ 2) := by
  have hg' : MemLp g (ENNReal.ofReal 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rwa [ENNReal.ofReal_ofNat]
  have h := max_quantile_le_holder N hN (r := 2) (by norm_num) g hg'
  have e1 : (1 : ℝ) + 2 / (2 - 1) * ((N : ℝ) - 1) = 2 * N - 1 := by ring
  have e2 : (1 : ℝ) / (2 / (2 - 1)) = 1 / 2 := by norm_num
  have e3 : (∫ u in (0:ℝ)..1, |g u| ^ (2 : ℝ)) = ∫ u in (0:ℝ)..1, g u ^ 2 := by
    simp only [Real.rpow_two, sq_abs]
  rw [e1, e2, e3, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  exact h

/-- Exponent bookkeeping for the sharpness examples with exponent `r > 1`. With
`α = (N-1)/(r-1)` and `r' = r/(r-1)`: `1 + rα = N + α` and `N + α = 1 + r'(N-1)`. The
hypothesis `r > 1` makes `r - 1` nonzero. -/
theorem exponent_bookkeeping (N : ℕ) {r : ℝ} (hr : 1 < r) :
    1 + r * (((N : ℝ) - 1) / (r - 1)) = N + ((N : ℝ) - 1) / (r - 1) ∧
      (N : ℝ) + ((N : ℝ) - 1) / (r - 1) = 1 + r / (r - 1) * ((N : ℝ) - 1) := by
  have h : r - 1 ≠ 0 := ne_of_gt (by linarith)
  have hk : ((N : ℝ) - 1) / (r - 1) * (r - 1) = (N : ℝ) - 1 := div_mul_cancel₀ _ h
  have hk2 : r / (r - 1) * ((N : ℝ) - 1) = r * (((N : ℝ) - 1) / (r - 1)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨by linear_combination hk, by linear_combination -hk - hk2⟩

/-- `1 + (N-1)²/(2N-1) = N²/(2N-1)` for `N ≥ 1` (so that `2N - 1 > 0`). -/
theorem one_add_sq_div_eq (N : ℕ) (hN : 1 ≤ N) :
    1 + ((N : ℝ) - 1) ^ 2 / (2 * (N : ℝ) - 1) = (N : ℝ) ^ 2 / (2 * (N : ℝ) - 1) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : (2 * (N : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
  rw [eq_div_iff ha, add_mul, div_mul_cancel₀ _ ha]
  ring

/-- Cauchy–Schwarz in the plane: `m + s t ≤ √(m² + s²) √(1 + t²)`, since
`(m² + s²)(1 + t²) - (m + s t)² = (m t - s)²`. -/
private lemma plane_cs (m s t : ℝ) :
    m + s * t ≤ Real.sqrt (m ^ 2 + s ^ 2) * Real.sqrt (1 + t ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (m * t - s)]))

/-- Plane Cauchy–Schwarz with `t = (N-1)/√(2N-1)`: for all reals `m, s` and `N ≥ 1`,
`m + s (N-1)/√(2N-1) ≤ √(m² + s²) √(1 + (N-1)²/(2N-1))`. On the page `m` is the mean and
`s` the standard deviation of `W`, so `m² + s² = ‖W‖₂²`. -/
theorem plane_cauchy_schwarz (N : ℕ) (hN : 1 ≤ N) (m s : ℝ) :
    m + s * (((N : ℝ) - 1) / Real.sqrt (2 * (N : ℝ) - 1)) ≤
      Real.sqrt (m ^ 2 + s ^ 2) *
        Real.sqrt (1 + ((N : ℝ) - 1) ^ 2 / (2 * (N : ℝ) - 1)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : (0 : ℝ) ≤ 2 * (N : ℝ) - 1 := by linarith
  have ht : (((N : ℝ) - 1) / Real.sqrt (2 * (N : ℝ) - 1)) ^ 2 =
      ((N : ℝ) - 1) ^ 2 / (2 * (N : ℝ) - 1) := by
    rw [div_pow, Real.sq_sqrt ha]
  have h := plane_cs m s (((N : ℝ) - 1) / Real.sqrt (2 * (N : ℝ) - 1))
  rwa [ht] at h

/-- The algebraic step behind the Hartley–David–Gumbel comparison (the probabilistic bound
itself is not proved here): for all reals `m, s` and `N ≥ 1`,
`m + s (N-1)/√(2N-1) ≤ (N/√(2N-1)) √(m² + s²)`, so the same constant `N/√(2N-1)` appears.
Combines `plane_cauchy_schwarz`
with `1 + (N-1)²/(2N-1) = N²/(2N-1)`. -/
theorem hartley_david_gumbel_le (N : ℕ) (hN : 1 ≤ N) (m s : ℝ) :
    m + s * (((N : ℝ) - 1) / Real.sqrt (2 * (N : ℝ) - 1)) ≤
      N / Real.sqrt (2 * (N : ℝ) - 1) * Real.sqrt (m ^ 2 + s ^ 2) := by
  refine (plane_cauchy_schwarz N hN m s).trans_eq ?_
  rw [one_add_sq_div_eq N hN, Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg N)]
  exact mul_comm _ _

/-- The rank of the pair of labels `i, j ∈ ZMod m`: `((i + j) mod m)/m`, a point of the
mesh `0, 1/m, …, (m-1)/m`. (For `m = 0` the division by zero gives `0`.) -/
noncomputable def rank (m : ℕ) (i j : ZMod m) : ℝ := ((i + j).val : ℝ) / m

/-- The rank distances on labels: `0` on the diagonal and `1 - ½ (rank m i j)^(N-1)` for
`i ≠ j`. The factor `½` keeps every off-diagonal distance in `[1/2, 1]`. -/
noncomputable def dX (m N : ℕ) (i j : ZMod m) : ℝ :=
  if i = j then 0 else 1 - 1 / 2 * rank m i j ^ (N - 1)

/-- The two-copy distances on `ZMod m × Bool`: `0` on the diagonal, `2` between the two
copies of the same label, and `1` between copies of different labels. -/
def dY (m : ℕ) (p q : ZMod m × Bool) : ℝ :=
  if p = q then 0 else if p.1 = q.1 then 2 else 1

/-- Every rank lies in `[0, 1)`. -/
theorem rank_mem (m : ℕ) (i j : ZMod m) : 0 ≤ rank m i j ∧ rank m i j < 1 := by
  unfold rank
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : NeZero m := ⟨hm.ne'⟩
    rw [div_lt_one (by exact_mod_cast hm)]
    exact_mod_cast ZMod.val_lt (i + j)

/-- The rank distances are symmetric, because `i + j = j + i`. -/
theorem dX_symm (m N : ℕ) (i j : ZMod m) : dX m N i j = dX m N j i := by
  unfold dX rank
  by_cases h : i = j
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_comm i j]

/-- Off the diagonal the rank distance lies in `[1/2, 1]`, since the rank power
`(rank m i j)^(N-1)` lies in `[0, 1]`. -/
theorem dX_mem (m N : ℕ) {i j : ZMod m} (hij : i ≠ j) :
    1 / 2 ≤ dX m N i j ∧ dX m N i j ≤ 1 := by
  obtain ⟨h0, h1⟩ := rank_mem m i j
  have hp0 : 0 ≤ rank m i j ^ (N - 1) := pow_nonneg h0 _
  have hp1 : rank m i j ^ (N - 1) ≤ 1 := pow_le_one₀ h0 h1.le
  rw [dX, ite_eq_right hij]
  constructor <;> linarith

private lemma dX_self (m N : ℕ) (i : ZMod m) : dX m N i i = 0 := by
  rw [dX, ite_eq_left rfl]

private lemma dX_nonneg (m N : ℕ) (i j : ZMod m) : 0 ≤ dX m N i j := by
  by_cases h : i = j
  · rw [h, dX_self]
  · linarith [(dX_mem m N h).1]

/-- The rank distance vanishes exactly on the diagonal. -/
theorem dX_eq_zero_iff (m N : ℕ) (i j : ZMod m) : dX m N i j = 0 ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    linarith [(dX_mem m N hij).1]
  · rintro rfl
    exact dX_self m N i

/-- The triangle inequality for the rank distances. For three distinct labels the two
shorter sides are each at least `1/2`, so their sum is at least `1`, the largest
possible side. -/
theorem dX_triangle (m N : ℕ) (i j k : ZMod m) :
    dX m N i k ≤ dX m N i j + dX m N j k := by
  by_cases hik : i = k
  · subst hik
    rw [dX_self]
    linarith [dX_nonneg m N i j, dX_nonneg m N j i]
  by_cases hij : i = j
  · subst hij
    rw [dX_self, zero_add]
  by_cases hjk : j = k
  · subst hjk
    rw [dX_self, add_zero]
  linarith [(dX_mem m N hik).2, (dX_mem m N hij).1, (dX_mem m N hjk).1]

/-- For a fixed label `i`, the ranks `rank m i j` over all labels `j` are a permutation of
the mesh `k/m`, `k = 0, …, m-1`: any function `F` of the rank has the same sum over `j`
as over the mesh. -/
theorem sum_rank_perm (m : ℕ) [NeZero m] (i : ZMod m) (F : ℝ → ℝ) :
    (∑ j : ZMod m, F (rank m i j)) = ∑ k : ZMod m, F ((k.val : ℝ) / m) :=
  Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ => rfl

private lemma dY_self (m : ℕ) (p : ZMod m × Bool) : dY m p p = 0 := by
  rw [dY, ite_eq_left rfl]

private lemma dY_mem (m : ℕ) {p q : ZMod m × Bool} (hpq : p ≠ q) :
    1 ≤ dY m p q ∧ dY m p q ≤ 2 := by
  rw [dY, ite_eq_right hpq]
  split_ifs <;> norm_num

private lemma dY_nonneg (m : ℕ) (p q : ZMod m × Bool) : 0 ≤ dY m p q := by
  by_cases h : p = q
  · rw [h, dY_self]
  · linarith [(dY_mem m h).1]

/-- The triangle inequality for the two-copy distances: off-diagonal values lie in
`[1, 2]`, so two off-diagonal sides sum to at least `2`. -/
theorem dY_triangle (m : ℕ) (p q r : ZMod m × Bool) :
    dY m p r ≤ dY m p q + dY m q r := by
  by_cases hpr : p = r
  · subst hpr
    rw [dY_self]
    linarith [dY_nonneg m p q, dY_nonneg m q p]
  by_cases hpq : p = q
  · subst hpq
    rw [dY_self, zero_add]
  by_cases hqr : q = r
  · subst hqr
    rw [dY_self, add_zero]
  linarith [(dY_mem m hpr).2, (dY_mem m hpq).1, (dY_mem m hqr).1]

/-- The crossing cost. In any pseudometric space, if `dist p q = 2` then every point `z`
has `(dist z p + dist z q)/2 ≥ 1`, by the triangle inequality `dist p q ≤ dist z p +
dist z q`. On the page `p, q` are the two copies of a label in a common embedding and
`z` is the label, matched to each copy with probability `1/2`. -/
theorem crossing_cost {Z : Type*} [PseudoMetricSpace Z] {p q : Z} (hpq : dist p q = 2)
    (z : Z) : 1 ≤ (dist z p + dist z q) / 2 := by
  have := dist_triangle_left p q z
  linarith

end RicciFlow.MeasureTheory.SamplingMomentsConstant
