/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field

/-! # Elementary steps of the isoperimetric inequality for varifolds

Source page: `geometric-measure-theory/varifold-iso.html` of the Differential Geometry Stacks
Project ("An isoperimetric inequality for varifolds", Chapter 11, §7). Let `1 ≤ m ≤ n` and let
`V` be an `m`-varifold in `ℝⁿ` with locally bounded first variation and weight `μ`. Write
`M = μ(ℝⁿ)` for its mass and `B` for the total variation of its first variation. Assume the mass
is positive and finite, `0 < M < ∞`, and the `m`-density of `V` is at least one at `μ`-almost
every point. The page proves `M ^ (1 - 1/m) ≤ C_m B` with `C_m = 4 · 3^m (2/ω_m)^(1/m)`, where
`ω_m` is the volume of the unit `m`-ball. The hypothesis `M > 0` is needed: the zero
`1`-varifold meets the density condition vacuously and has `B = 0`, and with the convention
`M ^ 0 = 1` for `m = 1` the bound would give `1 ≤ 0`. The final algebra here (section `#cover`)
assumes `M > 0` accordingly.

This file checks the real-number and metric steps of that argument. It does not define
varifolds, mass, first variation or density, and it does not prove the varifold inequality
itself (not proved here). Throughout, `m` is a real number, so `x ^ m` is `Real.rpow`.

* Section `#disks`: `N` disjoint unit-multiplicity disks of radius `a = 1/√N` have total area
  `N π a² = π` and total rim length `2 N π a = 2 π √N` (`disk_array_identities`).
* Section `#statement`: the ratio `M^(1-1/m)/B` is unchanged when `M` is replaced by `c^m M`
  and `B` by `c^(m-1) B` (`scale_invariant_ratio`); for `m = 2`, multiplying the weight by `ε`
  gives `√(εM)/(εB) = (√M/B)/√ε` (`weighted_ratio_eq`), which tends to `+∞` as `ε → 0⁺`
  (`weighted_ratio_tendsto`).
* Section `#select`: with `R = (2M/ω)^(1/m)` one has `ω R^m = 2M` and `M/t^m ≤ ω/2` for `t ≥ R`
  (`common_radius`); the averaging step finds `t ∈ (s, R)` with `g t > Q/(4R)` from
  `A(s) > 3Q/4`, `A(R) ≤ Q/2` and `A(s) ≤ A(R) + ∫_s^R g` (`exists_large_variation_ratio`).
* Item `#comparison` (and the remark on any factor `b` in `#why`): from
  `μ ≤ b^m t^m Q` and `Q/(4R) < β/t^m` follows `μ < 4 b^m R β`
  (`two_radius_comparison`, `triple_radius_comparison` for `b = 3`).
* Item `#five`: if two closed balls of radii `r ≤ 2s` and `s` meet, their centres are at distance
  at most `3s`, and the first ball lies in the concentric ball of radius `5s` about the second
  centre (`dist_le_three_and_closedBall_subset_five`); every radius `0 < r ≤ R` lies in a band
  `(R/2^(j+1), R/2^j]` (`exists_dyadic_band`). The disjoint selection itself is Mathlib's
  `Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall` (any enlargement factor
  `τ > 3`); it is not reproved here.
* Section `#cover`: `M ≤ K M^(1/m) B` with `M > 0` gives `M^(1-1/m) ≤ K B`
  (`rpow_one_sub_inv_le_of_le`), and with `K = 4 · 3^m (2/ω)^(1/m)` this turns the bound
  `M ≤ 4 · 3^m R B`, `R = (2M/ω)^(1/m)`, into `M^(1-1/m) ≤ C_m B` (`isoperimetric_of_mass_le`).
-/

namespace RicciFlow.MeasureTheory.VarifoldIsoperimetricSteps

open Filter Topology

/-- **Disk array** (page section `#disks`). Take `N ≥ 1` disjoint flat disks of radius
`a = 1/√N`. Their total area is `N π a² = π`, and their total rim length is
`2 N π a = 2 π √N`. So at fixed mass `π` the total first variation grows like `√N`.
The hypothesis `1 ≤ N` makes `√N` positive. -/
theorem disk_array_identities (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.pi * (1 / Real.sqrt N) ^ 2 = Real.pi ∧
      2 * (N : ℝ) * Real.pi * (1 / Real.sqrt N) = 2 * Real.pi * Real.sqrt N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN'.le
  constructor
  · rw [div_pow, one_pow, hsq]
    field_simp
  · calc 2 * (N : ℝ) * Real.pi * (1 / Real.sqrt N)
        = 2 * Real.pi * ((N : ℝ) / Real.sqrt N) := by ring
      _ = 2 * Real.pi * Real.sqrt N := by rw [Real.div_sqrt]

/-- **Scale invariance** (page section `#statement`). Dilation by `c > 0` multiplies the mass
`M` by `c^m` and the total first variation `B` by `c^(m-1)`; the ratio `M^(1-1/m)/B` does not
change. This is why the exponent on `M` is `1 - 1/m`. Uses `c > 0` and `M ≥ 0` to split the
power of a product, and `m ≠ 0` (from `0 < m`) for `m (1 - 1/m) = m - 1`. -/
theorem scale_invariant_ratio (c M B m : ℝ) (hc : 0 < c) (hM : 0 ≤ M) (hm : 0 < m) :
    (c ^ m * M) ^ (1 - 1 / m) / (c ^ (m - 1) * B) = M ^ (1 - 1 / m) / B := by
  have hcm : (c ^ m) ^ (1 - 1 / m) = c ^ (m - 1) := by
    rw [← Real.rpow_mul hc.le, mul_sub, mul_one, mul_one_div_cancel hm.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hc.le m) hM, hcm]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc _).ne'

/-- **Weighted disk** (page section `#statement`, case `m = 2`). Multiplying the weight by
`ε > 0` multiplies the mass by `ε`, hence `√M` by `√ε`, and the first variation `B` by `ε`.
The ratio becomes `√(εM)/(εB) = (√M/B)/√ε`. Only `ε > 0` is used. -/
theorem weighted_ratio_eq (ε M B : ℝ) (hε : 0 < ε) :
    Real.sqrt (ε * M) / (ε * B) = Real.sqrt M / B / Real.sqrt ε := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have h : ε * B = Real.sqrt ε * (B * Real.sqrt ε) := by
    rw [mul_comm B, ← mul_assoc, Real.mul_self_sqrt hε.le]
  rw [Real.sqrt_mul hε.le, div_div, h, mul_div_mul_left _ _ hs.ne']

/-- **The density lower bound is essential** (page section `#statement`). For `M > 0` and
`B > 0`, the ratio `√(εM)/(εB)` of the weighted disk tends to `+∞` as `ε → 0⁺`. So no bound
`√M ≤ C B` can hold without a lower bound on the density. -/
theorem weighted_ratio_tendsto (M B : ℝ) (hM : 0 < M) (hB : 0 < B) :
    Tendsto (fun ε : ℝ => Real.sqrt (ε * M) / (ε * B)) (𝓝[>] 0) atTop := by
  have hk : 0 < Real.sqrt M / B := div_pos (Real.sqrt_pos.mpr hM) hB
  have h1 : Tendsto (fun ε : ℝ => Real.sqrt ε⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero
  refine (h1.const_mul_atTop hk).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [weighted_ratio_eq ε M B hε, Real.sqrt_inv, div_eq_mul_inv (Real.sqrt M / B)]

/-- **Common radius** (page section `#select`). For mass `M > 0`, `ω > 0` (the volume of the
unit `m`-ball in the application) and `m > 0`, the radius `R = (2M/ω)^(1/m)` satisfies
`ω R^m = 2M`, and every `t ≥ R` has `M/t^m ≤ ω/2`: a ball of radius `t ≥ R` carries at most
half the flat-disk volume `ω t^m`. The positivity of `m` is used both for `(x^(1/m))^m = x` and
for the monotonicity of `t ↦ t^m`. -/
theorem common_radius (M ω m : ℝ) (hM : 0 < M) (hω : 0 < ω) (hm : 0 < m) :
    ω * ((2 * M / ω) ^ (1 / m)) ^ m = 2 * M ∧
      ∀ t : ℝ, (2 * M / ω) ^ (1 / m) ≤ t → M / t ^ m ≤ ω / 2 := by
  have hx : 0 < 2 * M / ω := by positivity
  have hR : ((2 * M / ω) ^ (1 / m)) ^ m = 2 * M / ω := by
    rw [one_div, Real.rpow_inv_rpow hx.le hm.ne']
  refine ⟨by rw [hR]; field_simp, fun t ht => ?_⟩
  have hRpos : 0 < (2 * M / ω) ^ (1 / m) := Real.rpow_pos_of_pos hx _
  have htm : 2 * M / ω ≤ t ^ m := by
    rw [← hR]
    exact Real.rpow_le_rpow hRpos.le ht hm.le
  have htpos : 0 < t ^ m := lt_of_lt_of_le hx htm
  rw [div_le_iff₀ htpos]
  calc M = ω / 2 * (2 * M / ω) := by field_simp
    _ ≤ ω / 2 * t ^ m := by gcongr

/-- **Averaging step** (page section `#select`). Let `Q > 0` and `0 < s < R`. Suppose
`A(s) > 3Q/4`, `A(R) ≤ Q/2` and `A(s) ≤ A(R) + ∫_s^R g`. Then some `t` with `s < t < R` has
`g(t) > Q/(4R)`. In the application `A(t) = t^(-m) μ(B_t(x))` and `g(t) = t^(-m) β(B_t(x))`.

Proof idea: otherwise `∫_s^R g ≤ (R - s) Q/(4R) < Q/4` (strict because `s > 0`), while the
hypotheses give `∫_s^R g ≥ A(s) - A(R) > Q/4`. No integrability of `g` is assumed: Lean's
integral of a non-integrable function is `0`, and then the hypotheses already contradict
each other. -/
theorem exists_large_variation_ratio (A g : ℝ → ℝ) (Q R s : ℝ) (hQ : 0 < Q) (hs : 0 < s)
    (hsR : s < R) (hAs : 3 * Q / 4 < A s) (hAR : A R ≤ Q / 2)
    (hrad : A s ≤ A R + (∫ t in s..R, g t)) :
    ∃ t ∈ Set.Ioo s R, Q / (4 * R) < g t := by
  by_contra hcon
  have hle : ∀ t ∈ Set.Ioo s R, g t ≤ Q / (4 * R) := fun t ht =>
    not_lt.mp fun hlt => hcon ⟨t, ht, hlt⟩
  have hR : 0 < R := hs.trans hsR
  have hint : (∫ t in s..R, g t) ≤ (R - s) * (Q / (4 * R)) := by
    by_cases hg : IntervalIntegrable g _root_.MeasureTheory.MeasureSpace.volume s R
    · calc (∫ t in s..R, g t) ≤ ∫ _ in s..R, Q / (4 * R) :=
            intervalIntegral.integral_mono_on_of_le_Ioo hsR.le hg intervalIntegrable_const hle
        _ = (R - s) * (Q / (4 * R)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    · rw [intervalIntegral.integral_undef hg]
      exact mul_nonneg (sub_nonneg.mpr hsR.le) (by positivity)
  have hlt : (R - s) * (Q / (4 * R)) < Q / 4 := by
    have h1 : R * (Q / (4 * R)) = Q / 4 := by field_simp
    have h2 : 0 < s * (Q / (4 * R)) := by positivity
    rw [sub_mul, h1]
    linarith
  linarith

/-- **Two-radius comparison** (page item `#comparison` and the remark in `#why`). Let `b > 0`,
`t > 0`, `R > 0`. If the mass of the enlarged ball satisfies `μ ≤ b^m t^m Q` (the mass ratio is
at most `Q` at radius `b t`) and the variation ratio satisfies `Q/(4R) < β/t^m`, then
`μ < 4 b^m R β`. The second hypothesis says `t^m Q < 4 R β`; multiply by `b^m > 0`.
The page states `≤`; the strict form proved here is stronger. -/
theorem two_radius_comparison (b m t R Q β μ : ℝ) (hb : 0 < b) (ht : 0 < t) (hR : 0 < R)
    (hμ : μ ≤ b ^ m * t ^ m * Q) (hβ : Q / (4 * R) < β / t ^ m) :
    μ < 4 * b ^ m * R * β := by
  have htm : 0 < t ^ m := Real.rpow_pos_of_pos ht m
  have hbm : 0 < b ^ m := Real.rpow_pos_of_pos hb m
  have hkey : t ^ m * Q < 4 * R * β := by
    rw [div_lt_div_iff₀ (by positivity) htm] at hβ
    linarith
  calc μ ≤ b ^ m * (t ^ m * Q) := by rw [← mul_assoc]; exact hμ
    _ < b ^ m * (4 * R * β) := mul_lt_mul_of_pos_left hkey hbm
    _ = 4 * b ^ m * R * β := by ring

/-- **Triple-radius comparison** (page item `#comparison`): the case `b = 3` of
`two_radius_comparison`. With `μ = μ(B_{3t}(x)) ≤ 3^m t^m Q` and `β = β(B_t(x))` satisfying
`Q/(4R) < β/t^m`, it gives `μ(B_{3t}(x)) < 4 · 3^m R β(B_t(x))`. -/
theorem triple_radius_comparison (m t R Q β μ : ℝ) (ht : 0 < t) (hR : 0 < R)
    (hμ : μ ≤ (3 : ℝ) ^ m * t ^ m * Q) (hβ : Q / (4 * R) < β / t ^ m) :
    μ < 4 * (3 : ℝ) ^ m * R * β :=
  two_radius_comparison 3 m t R Q β μ (by norm_num) ht hR hμ hβ

/-- **Three for centres, five for balls** (page item `#five`). In a pseudometric space, let the
closed balls `B̄(x, r)` and `B̄(y, s)` meet, with `r ≤ 2s`. Then `dist x y ≤ r + s ≤ 3s`, and
every point of `B̄(x, r)` is within `2r + s ≤ 5s` of `y`. -/
theorem dist_le_three_and_closedBall_subset_five {X : Type*} [PseudoMetricSpace X] {x y : X}
    {r s : ℝ} (h : (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty)
    (hrs : r ≤ 2 * s) :
    dist x y ≤ 3 * s ∧ Metric.closedBall x r ⊆ Metric.closedBall y (5 * s) := by
  obtain ⟨z, hzx, hzy⟩ := h
  rw [Metric.mem_closedBall] at hzx hzy
  have hxy : dist x y ≤ r + s :=
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ ≤ r + s := add_le_add (by rwa [dist_comm]) hzy
  refine ⟨by linarith, fun w hw => ?_⟩
  rw [Metric.mem_closedBall] at hw ⊢
  linarith [dist_triangle w x y]

/-- **Dyadic bands** (page item `#five`). Every radius `r` with `0 < r ≤ R` lies in some band
`(R/2^(j+1), R/2^j]`, `j ∈ ℕ`. -/
theorem exists_dyadic_band (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    ∃ j : ℕ, R / 2 ^ (j + 1) < r ∧ r ≤ R / 2 ^ j := by
  obtain ⟨n, hn1, hn2⟩ :=
    exists_nat_pow_near ((one_le_div hr).mpr hrR) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    rwa [div_lt_iff₀ hr, mul_comm] at hn2
  · rw [le_div_iff₀ (by positivity)]
    rwa [le_div_iff₀ hr, mul_comm] at hn1

/-- **Final algebra** (page section `#cover`). If `M > 0` and `M ≤ K M^(1/m) B`, then
`M^(1-1/m) ≤ K B`: divide by `M^(1/m) > 0`. No sign condition on `K`, `B` or `m` is needed.
For `m = 1` the left side is `M^0 = 1`. -/
theorem rpow_one_sub_inv_le_of_le (M K B m : ℝ) (hM : 0 < M) (h : M ≤ K * M ^ (1 / m) * B) :
    M ^ (1 - 1 / m) ≤ K * B := by
  have hp : 0 < M ^ (1 / m) := Real.rpow_pos_of_pos hM _
  rw [Real.rpow_sub hM, Real.rpow_one, div_le_iff₀ hp]
  exact h.trans_eq (by ring)

/-- **The constant `C_m`** (page section `#cover`). For `M > 0` and `ω > 0`, the covering bound
`M ≤ 4 · 3^m R B` with `R = (2M/ω)^(1/m)` implies `M^(1-1/m) ≤ 4 · 3^m (2/ω)^(1/m) B`. With
`ω = ω_m` the right-hand constant is the page's `C_m`. Uses `ω > 0` and `M > 0` to split
`(2M/ω)^(1/m) = (2/ω)^(1/m) M^(1/m)`. -/
theorem isoperimetric_of_mass_le (M ω B m : ℝ) (hM : 0 < M) (hω : 0 < ω)
    (h : M ≤ 4 * (3 : ℝ) ^ m * (2 * M / ω) ^ (1 / m) * B) :
    M ^ (1 - 1 / m) ≤ 4 * (3 : ℝ) ^ m * (2 / ω) ^ (1 / m) * B := by
  have hsplit : (2 * M / ω) ^ (1 / m) = (2 / ω) ^ (1 / m) * M ^ (1 / m) := by
    rw [mul_div_right_comm, Real.mul_rpow (by positivity) hM.le]
  apply rpow_one_sub_inv_le_of_le M _ B m hM
  rw [hsplit] at h
  exact h.trans_eq (by ring)

end RicciFlow.MeasureTheory.VarifoldIsoperimetricSteps
