/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section09

/-!
# Section 9 refuter audit: the slow-branch New Estimate 1

Lean-checked numerical and analytic stress tests for the proof of New Estimate 1 in
`paper/generic-type-i.tex`, Section 9, lines 4646--9063.  The file audits

* `lem:slow-accumulated` (lines 5507--5659), in particular the moving tube `𝒟_j` (5569--5588),
  the barrier `F₀` (5590--5603), the lateral barrier `F_∂` (5605--5641) and the exponent split
  (5643--5656);
* `lem:slow-restart` (5693--5903), in particular the tube-gap condition `L(1-√q_+)>d+C₁`
  (line 5815) and the threshold `C₁₆ ε^{σ/p} < η₀` (5816);
* `thm:slow-fixed-test` (8573--8925), in particular the exponent bookkeeping at 8608--8616 and
  the fixed-collar barrier at 5875--5900;
* `cor:nonrapid-fixed-test` (8928--9062), in particular the preliminary rate `D(s)=O(s^{-2})`
  (9008--9016) and the exponent relation `log(1/ε) = Z/3 + O(1)` (9021--9024).

Theorems marked "stress test" are *algebraic*: they show that a specific inference is not valid
as stated (for example "coefficient > 1 implies containment"), or that a constant must depend
on `ε`.  They are not counterexamples to the manuscript's claims unless explicitly said so.
Theorems marked "certificate" check the arithmetic of the manuscript's constants.

## Sources
* Manuscript `paper/generic-type-i.tex`, Section 9, lines 4646--9063.
* Frozen statement layer `GenericTypeI/Statements/Section09.lean` (snapshot `s18-46b26b9`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open DifferentialGeometry
open scoped ENNReal Topology Manifold ContDiff BigOperators

namespace GenericTypeI

namespace Sec09Audit

/-! ## 1. The moving tube of `lem:slow-accumulated` (lines 5569--5588)

The manuscript sets `L² = 8 log(1/ε)`, `u = 1/10`, `λ_j = q^j`,
`Λ(t) = λ(t) + u λ_j`, `E_j = (L-d-1)/√(1+u q_+)` and
`𝒟_j(t) = {|x| < B₀ + E_j √Λ(t)}` (lines 5570--5574).  It then claims (lines 5579--5582)
that at the final time `𝒟_j(t_j)` contains `|x| ≤ l_j + C₁ √(λ_{j-1})`, with
`l_j = B₀ + L √λ_j`, because the coefficient of `L` in `E_j √(1+u)` tends to
`√((1+u)/(1+u q_+)) > 1`. -/

/-- `L = √(8 log(1/ε))` (manuscript line 5377). -/
noncomputable def slowL (ε : ℝ) : ℝ := Real.sqrt (8 * Real.log (1 / ε))

/-- `E_j = (L - d - 1)/√(1 + u q_+)` (manuscript line 5573). -/
noncomputable def tubeE (u qp L d : ℝ) : ℝ := (L - d - 1) / Real.sqrt (1 + u * qp)

/-- The moving-tube radius `B₀ + E_j √(1+u) √λ_j` at the observation time `t_j`, in units
`r = √λ_j` (manuscript line 5574). -/
noncomputable def tubeRadius (B₀ u qp L d r : ℝ) : ℝ :=
  B₀ + tubeE u qp L d * Real.sqrt (1 + u) * r

/-- The requested tube `l_j + C₁ √(λ_{j-1})` at the observation time, in units `r = √λ_j`
(manuscript line 5579--5580). -/
noncomputable def targetRadius (B₀ L C₁ q r : ℝ) : ℝ :=
  B₀ + (L + C₁ / Real.sqrt q) * r

/-- Adding the same constant to two multiples of a positive `r` preserves the order. -/
private lemma add_mul_le_add_mul_iff {B a b r : ℝ} (hr : 0 < r) :
    B + a * r ≤ B + b * r ↔ a ≤ b := by
  constructor
  · intro h
    have h' : a * r ≤ b * r := by linarith
    exact (mul_le_mul_iff_of_pos_right hr).mp h'
  · intro h
    have h' : a * r ≤ b * r := (mul_le_mul_iff_of_pos_right hr).mpr h
    linarith

/-- **Stress test (exact form of the moving-tube containment, lines 5579--5582).**
At the final time `t_j` the moving tube contains the requested ball if and only if
`(L - d - 1) √(1+u) ≥ (L + C₁/√q) √(1+u q_+)`.  In particular the containment is *not*
equivalent to the coefficient statement `√((1+u)/(1+u q_+)) > 1` used at lines 5580--5582. -/
theorem tube_contains_target_iff
    {B₀ L d C₁ u qp q r : ℝ} (hr : 0 < r) (h1 : 0 < 1 + u * qp) :
    targetRadius B₀ L C₁ q r ≤ tubeRadius B₀ u qp L d r ↔
      (L + C₁ / Real.sqrt q) * Real.sqrt (1 + u * qp) ≤
        (L - d - 1) * Real.sqrt (1 + u) := by
  have hs : 0 < Real.sqrt (1 + u * qp) := Real.sqrt_pos.2 h1
  rw [targetRadius, tubeRadius, tubeE, add_mul_le_add_mul_iff hr]
  constructor
  · intro h
    calc (L + C₁ / Real.sqrt q) * Real.sqrt (1 + u * qp)
        ≤ (((L - d - 1) / Real.sqrt (1 + u * qp)) * Real.sqrt (1 + u)) *
            Real.sqrt (1 + u * qp) :=
          mul_le_mul_of_nonneg_right h (le_of_lt hs)
      _ = (L - d - 1) * Real.sqrt (1 + u) := by
          rw [div_mul_eq_mul_div, mul_comm]
          field_simp
  · intro h
    have h' : (L + C₁ / Real.sqrt q) * Real.sqrt (1 + u * qp) ≤
        (L - d - 1) * Real.sqrt (1 + u) := h
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    exact h'

/-- **Purely algebraic stress test (not a manuscript parameter regime).**
With `ε = exp(-100)` (`L = √800`), `q = q_+ = 99/100`, `d = 4`, `C₁ = 1`, `u = 1/10`, the
moving tube is strictly smaller than `l_j + C₁ √(λ_{j-1})`, although the coefficient
`√((1+u)/(1+u q_+))` is `> 1`.  The value `d = 4` is admissible as a collar margin when
`D = 1` (line 5333 requires `d > 3D ≥ 3`); the value `ε = exp(-100)` is far above the
threshold at which the containment actually holds.  The theorem isolates the algebraic
inference "coefficient > 1 implies containment", which is false; it is not a counterexample
to the manuscript's claim (that claim is true for sufficiently small `ε`, see
`containment_forces_L_gt_6293`). -/
theorem tube_containment_fails_at_exp_neg_100 :
    ¬ targetRadius 0 (Real.sqrt 800) 1 (99 / 100) 1 ≤
        tubeRadius 0 (1 / 10) (99 / 100) (Real.sqrt 800) 4 1 := by
  have hLub : Real.sqrt 800 < 283 / 10 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hLlb : 28 < Real.sqrt 800 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hratio : Real.sqrt (11 / 10) / Real.sqrt (1099 / 1000) < 1001 / 1000 := by
    have hsq : Real.sqrt (11 / 10) < (1001 / 1000) * Real.sqrt (1099 / 1000) := by
      rw [Real.sqrt_lt (by norm_num) (by positivity)]
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hpos : 0 < Real.sqrt (1099 / 1000) := Real.sqrt_pos.2 (by norm_num)
    rw [div_lt_iff₀ hpos]
    linarith
  have hkey : (Real.sqrt 800 - 5) * (Real.sqrt (11 / 10) / Real.sqrt (1099 / 1000)) <
      Real.sqrt 800 := by
    have hstep : Real.sqrt 800 - 5 < 283 / 10 - 5 := by linarith
    have h₂ : 0 < Real.sqrt (11 / 10) / Real.sqrt (1099 / 1000) := by positivity
    calc (Real.sqrt 800 - 5) * (Real.sqrt (11 / 10) / Real.sqrt (1099 / 1000))
        < (283 / 10 - 5) * (Real.sqrt (11 / 10) / Real.sqrt (1099 / 1000)) :=
          mul_lt_mul_of_pos_right hstep h₂
      _ < (283 / 10 - 5) * (1001 / 1000) := by
          apply mul_lt_mul_of_pos_left hratio
          norm_num
      _ < 28 := by norm_num
      _ < Real.sqrt 800 := hLlb
  have heq : tubeRadius 0 (1 / 10) (99 / 100) (Real.sqrt 800) 4 1 =
      (Real.sqrt 800 - 5) * (Real.sqrt (11 / 10) / Real.sqrt (1099 / 1000)) := by
    rw [tubeRadius, tubeE]
    norm_num
    field_simp
    ring
  have htarget : targetRadius 0 (Real.sqrt 800) 1 (99 / 100) 1 =
      Real.sqrt 800 + 1 / Real.sqrt (99 / 100) := by
    rw [targetRadius]
    norm_num
  rw [heq, htarget]
  have hpos : 0 < 1 / Real.sqrt (99 / 100 : ℝ) := by positivity
  linarith


/-! ## 2. Why the `B_ext` route cannot work (translation defect)

The previous worker's Lean reduction bounded the enlarged tube by a *single* inclusion
`l_k + C₁ √(λ_{k-1}) ≤ B_ext √λ_k + L √λ_k` with `B_ext = B₀/√ε + √(8 log(1/ε)) + C₁/√q`.
The next two theorems show that (i) any such single constant must be at least `B₀/√λ_k`, hence
at least `B₀/√ε` at the last block, and (ii) a constant of that size destroys the uniform power
gain `C ε^{σ/p}`.  The manuscript avoids this by using the *offset* tube `B₀ + E_j √Λ(t)`
(lines 5572--5574), whose extra `B₀` does not have to be absorbed into a coefficient of `√λ_k`. -/

/-- **Stress test: a single coefficient `B_ext` must absorb `B₀/r`.**
If `B₀ + L r + C₁ r' ≤ B_ext r + L r` with `B₀ > 0`, `r > 0` and `C₁ r' ≥ 0`, then
`B_ext ≥ B₀/r`.  Since `r = √λ_k` and `λ_{n_bl} = ε`, a uniform `B_ext` valid at `k = n_bl`
must satisfy `B_ext ≥ B₀/√ε`. -/
theorem uniform_Bext_forces_inverse_sqrt
    {B₀ L C₁ Bext r r' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r')
    (hC₁ : 0 ≤ C₁)
    (h : B₀ + L * r + C₁ * r' ≤ Bext * r + L * r) :
    B₀ / r ≤ Bext := by
  have h1 : B₀ + C₁ * r' ≤ Bext * r := by linarith
  have h2 : B₀ ≤ Bext * r := by nlinarith [mul_nonneg hC₁ hr']
  rw [div_le_iff₀ hr]
  linarith

/-- **Stress test: a constant of size `B_ext/√ε` kills every power gain.**
If `σ - 1/2 - σ/p < 0`, then for every `Bext > 0` and `C > 0` there is `ε ∈ (0,1)` with
`C ε^{σ/p} < Bext ε^{σ-1/2}`.  Hence a bound with constant `B_ext/√ε` cannot imply the
manuscript's uniform bound `C ε^{σ/p}` (line 5654) with the same exponent. -/
theorem eps_dependent_constant_defeats_gain
    {Bext C σ p : ℝ} (hBext : 0 < Bext)
    (hα : σ - 1 / 2 - σ / p < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ C * ε ^ (σ / p) < Bext * ε ^ (σ - 1 / 2) := by
  have htend : Tendsto (fun ε : ℝ => ε ^ (σ - 1 / 2 - σ / p)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero hα
  have hbig : ∀ᶠ ε : ℝ in 𝓝[>] 0, C / Bext < ε ^ (σ - 1 / 2 - σ / p) :=
    htend.eventually (eventually_gt_atTop (C / Bext))
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε using hε
  obtain ⟨ε, hεsmall, hεbig⟩ := (hsmall.and hbig).exists
  obtain ⟨hε1, hε2⟩ := hεsmall
  refine ⟨ε, hε1, hε2, ?_⟩
  have hε : 0 < ε := hε1
  have h1 : C < Bext * ε ^ (σ - 1 / 2 - σ / p) := by
    have := (div_lt_iff₀ hBext).mp hεbig
    linarith
  have h2 : ε ^ (σ - 1 / 2 - σ / p) * ε ^ (σ / p) = ε ^ (σ - 1 / 2) := by
    rw [← Real.rpow_add hε]
    ring_nf
  calc C * ε ^ (σ / p)
      < (Bext * ε ^ (σ - 1 / 2 - σ / p)) * ε ^ (σ / p) :=
        mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hε _)
    _ = Bext * ε ^ (σ - 1 / 2) := by rw [mul_assoc, h2]

/-- **Certificate: for the manuscript's `p = 11/10` and any `σ < 11/10`, the exponent in the
previous stress test is negative.**  (`σ < p` follows from `σ/p < 1`, which the frozen
`HasSlowAccumulatedEstimate` assumes.) -/
theorem paper_exponent_negative {σ : ℝ} (hσ : σ < 11 / 10) :
    σ - 1 / 2 - σ / (11 / 10 : ℝ) < 0 := by
  have h : σ / (11 / 10 : ℝ) = σ * (10 / 11) := by field_simp
  rw [h]
  nlinarith

/-! ## 3. Certificates for the barrier constants of `lem:slow-accumulated`

`p = 11/10`, `P = 6/5`, `d₀ = 3p/2 = 33/20`, `D₀ = 8/p = 80/11`, `b_r ≤ 1.12 = 28/25`,
`b_tot = b_r + b_d ≤ 1.13 = 113/100`, `κ₁ = 6/25`, `β₁ = 57/50`, `u = 1/10`, `c₁ = 97/100`
(lines 5590--5591, 5605, 5877, 5888--5892). -/

/-- **Certificate: the basic inequalities of the barrier.** -/
theorem barrier_constants :
    (4 : ℝ) * (6 / 5) < 80 / 11 ∧ (11 / 10 : ℝ) < 33 / 20 ∧
      (113 / 100 : ℝ) < 33 / 20 ∧ 4 * (6 / 5 - 101 / 100) = 19 / 25 := by
  norm_num

/-- **Certificate: the `λ_*` split at line 5650--5652.**
With `λ_* = 1/20` the fraction `8λ_*/(D₀ - 4P)` is at most `(d₀ - 1.13)/2`, so the "below
`λ_*`" case gains the exponent `(d₀ - b_tot)/2 = 13/50 > 0`. -/
theorem lambdaStar_split :
    (8 * (1 / 20 : ℝ)) / (80 / 11 - 4 * (6 / 5)) ≤ (33 / 20 - 113 / 100) / 2 := by
  norm_num

/-- **Certificate: the fraction `8λ/(D₀ - 4P + 4Pλ)` is at most `p = 8/D₀` on `0 < λ ≤ 1`**
(line 5650--5651).  Together with `p < d₀` this is the "above `λ_*`" gain. -/
theorem barrier_fraction_le_p :
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      8 * lam / (80 / 11 - 4 * (6 / 5) + 4 * (6 / 5) * lam) ≤ 11 / 10 := by
  intro lam hlam0 hlam1
  have hden : (0 : ℝ) < 80 / 11 - 4 * (6 / 5) + 4 * (6 / 5) * lam := by nlinarith
  rw [div_le_iff₀ hden]
  nlinarith

/-- **Certificate: `b_d ≤ 1/100` once `b₀² ≤ 19/2500`** (line 5590). -/
theorem bd_le_one_hundredth {b₀ : ℝ} (hb : b₀ ^ 2 ≤ 19 / 2500) :
    b₀ ^ 2 / (4 * (6 / 5 - 101 / 100)) ≤ 1 / 100 := by
  have hden : (0 : ℝ) < 4 * (6 / 5 - 101 / 100) := by norm_num
  rw [div_le_iff₀ hden]
  nlinarith

/-- **Certificate: `b_tot = b_r + b_d ≤ 113/100`** (line 5591). -/
theorem btot_le {br bd : ℝ} (hbr : br ≤ 28 / 25) (hbd : bd ≤ 1 / 100) :
    br + bd ≤ 113 / 100 := by linarith

/-- **Certificate: the quadratic coefficient of the lateral barrier is positive**
(`κ₁(1 - 4ακ₁) > 0` for `κ₁ = 6/25`, `α ≤ 101/100`; lines 5616--5620). -/
theorem kappa_quadratic_positive :
    (0 : ℝ) < (6 / 25) * (1 - 4 * (101 / 100) * (6 / 25)) := by
  norm_num

/-- **Certificate: the constant lateral term gains, `8κ₁/(1+u) > β₁`** (line 5641). -/
theorem kappa_constant_gain :
    (57 / 50 : ℝ) < 8 * (6 / 25) / (1 + 1 / 10) := by
  norm_num

/-- **Certificate: the nonconstant lateral terms gain for every `q_+ < 1`**
(lines 5634--5641). -/
theorem kappa_axial_gain_pos {qp : ℝ} (hqp0 : 0 < qp) (hqp1 : qp < 1) :
    (0 : ℝ) < 1 / (1 + (1 / 10) * qp) - 1 / (1 + 1 / 10) := by
  have h1 : (0 : ℝ) < 1 + (1 / 10) * qp := by nlinarith
  have h2 : (0 : ℝ) < 1 + 1 / 10 := by norm_num
  have hlt : (1 : ℝ) + (1 / 10) * qp < 1 + 1 / 10 := by nlinarith
  have := one_div_lt_one_div_of_lt h1 hlt
  linarith

/-- **Certificate: the fixed-collar exponent inequality of lines 5891--5894, first pair
`(K₀, θ) = (8, 3/2)`.** -/
theorem fixed_collar_gain_value :
    (11 / 10 : ℝ) * (3 / 2) + (57 / 50 - 11 / 10) <
      (6 / 25) * (97 / 100) ^ 2 * 8 := by
  norm_num

/-- **Certificate: the fixed-collar exponent inequality of lines 5891--5894, second pair
`(K₀, θ) = (12, 199/100)`.** -/
theorem fixed_collar_gain_derivative :
    (11 / 10 : ℝ) * (199 / 100) + (57 / 50 - 11 / 10) <
      (6 / 25) * (97 / 100) ^ 2 * 12 := by
  norm_num

/-- **Certificate: the second pair satisfies `pθ > 1.13`** (line 5870--5873: "the strict
inequalities used for `F₀` are `K₀/D₀ < pθ` and `pθ > 1.13`"). -/
theorem theta_second_pair :
    (113 / 100 : ℝ) < (11 / 10) * (199 / 100) := by
  norm_num

/-- **Certificate: the first pair satisfies `pθ > 1.13`.** -/
theorem theta_first_pair :
    (113 / 100 : ℝ) < (11 / 10) * (3 / 2) := by
  norm_num


/-! ## 4. The preliminary rate `D(s) = O(s^{-2})` of `cor:nonrapid-fixed-test`
(lines 9008--9016)

The proof combines the lower bound `c D_*^{2/3} ≤ |a|²` (from the cubic identity
`(32/3)a³ = D_*(1+o(1))`) with the upper bound `|a|² ≤ C D_*^{1/2} S^{-1/3}` (from CM
Theorem 9.1) to conclude `D_* ≤ C' S^{-2}`.  The next theorem checks that arithmetic with
`d = D_*^{1/6}` (so that `D_*^{2/3} = d^4` and `D_*^{1/2} = d^3`). -/

/-- **Certificate: the arithmetic of the preliminary rate.**
If `D = d^6`, `c d^4 ≤ a²` and `a² ≤ C d^3 S^{-1/3}`, then `D ≤ (C/c)^6 S^{-2}`. -/
theorem preliminary_rate_arithmetic
    {D a d S C c : ℝ} (hD : D = d ^ 6) (hd : 0 < d) (hS : 0 < S)
    (hc : 0 < c) (hlow : c * d ^ 4 ≤ a ^ 2)
    (hhigh : a ^ 2 ≤ C * d ^ 3 * S ^ (-(1 / 3) : ℝ)) :
    D ≤ (C / c) ^ 6 * S ^ (-(2 : ℝ)) := by
  have hd3 : (0 : ℝ) < d ^ 3 := by positivity
  have h1 : c * d ≤ C * S ^ (-(1 / 3) : ℝ) := by
    have h := hlow.trans hhigh
    have h' : d ^ 3 * (c * d) ≤ d ^ 3 * (C * S ^ (-(1 / 3) : ℝ)) := by nlinarith [h]
    exact (mul_le_mul_iff_of_pos_left hd3).mp h'
  have h2 : d ≤ (C / c) * S ^ (-(1 / 3) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h3 : d ^ 6 ≤ ((C / c) * S ^ (-(1 / 3) : ℝ)) ^ 6 :=
    pow_le_pow_left₀ hd.le h2 6
  have h4 : ((C / c) * S ^ (-(1 / 3) : ℝ)) ^ 6 = (C / c) ^ 6 * S ^ (-(2 : ℝ)) := by
    rw [mul_pow]
    have h5 : (S ^ (-(1 / 3) : ℝ)) ^ 6 = S ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le]
      congr 1
      norm_num
    rw [h5]
  rw [hD]
  rw [h4] at h3
  exact h3

/-- **Certificate: the slack in the chart/integral comparison of lines 8948--8956.**
With `p = 2` and `d = min(1/20, 1/(8(p+1))) = 1/24`, the exponent
`1/4 - 11d/4` of the comparison `(log S)^2/S ≤ D_*^d S^{-3(1+d)/4}` (using `D_* ≥ S^{-p}`)
equals `13/96 > 0`. -/
theorem cor_nonrapid_exponent_slack :
    (0 : ℝ) < 1 / 4 - 11 * (1 / 24) / 4 := by
  norm_num

/-- **Certificate: `sqrt (I σ) ≤ D_*^{1/2} S^{-3/8}`** from `I σ ≤ e^{-(1+d)Y}` and
`Y = Z + 3U/4` (lines 8900--8904): the exponents `(1+d)/2 ≥ 1/2` and `3(1+d)/8 ≥ 3/8`
for `d > 0`. -/
theorem cutoff_exponent_monotone {d : ℝ} (hd : 0 < d) :
    (1 : ℝ) / 2 ≤ (1 + d) / 2 ∧ (3 : ℝ) / 8 ≤ 3 * (1 + d) / 8 := by
  constructor <;> nlinarith

/-- **Certificate: the leading-order identity `log(1/ε) = Z/3 - (1/3)log 6` for the exact
model `ε³ = 6D_*`** (line 9024).  Here `Z = log(1/D_*)`.  The manuscript only has
`(32/3)a³ = D_*(1+o(1))`; this theorem is the `e = 0` case, and the `1+o(1)` case is
`log_eps_eq_third_log_D_of_cubic`. -/
theorem log_eps_eq_third_log_D {D : ℝ} (hD : 0 < D) :
    Real.log (1 / (6 * D) ^ ((1 : ℝ) / 3)) =
      (1 / 3) * Real.log (1 / D) - (1 / 3) * Real.log 6 := by
  have h6D : (0 : ℝ) < 6 * D := by positivity
  have hlogD : Real.log (1 / D) = -Real.log D := by
    rw [one_div, Real.log_inv]
  rw [one_div, Real.log_inv, Real.log_rpow h6D,
    Real.log_mul (by norm_num) (ne_of_gt hD), hlogD]
  ring

/-- **Certificate: `(4a)³ = 6 D_*` when `a³ = (3/32) D_*`** (the substitution `ε = 4a` of
line 9021 together with the cubic identity `(32/3) a³ = D_*` of line 9006). -/
theorem eps_cubed_eq_six_D {D a : ℝ} (ha : a ^ 3 = (3 / 32) * D) :
    (4 * a) ^ 3 = 6 * D := by
  nlinarith

/-- **Certificate: the `1+o(1)` form of the cubic relation (lines 9000 and 9021).**
The manuscript gives `(32/3)a³ = D_*(1+o(1))`, not an exact equality.  With
`a³ = (3/32)·D·(1+e)` the substitution `ε = 4a` gives `(4a)³ = 6·D·(1+e)`. -/
theorem eps_cubed_eq_six_D_mul {D a e : ℝ}
    (ha : a ^ 3 = (3 / 32) * D * (1 + e)) :
    (4 * a) ^ 3 = 6 * D * (1 + e) := by
  nlinarith

/-- **Certificate: `log(1/ε) = Z/3 + O(1)` from the manuscript's `1+o(1)` relation.**
If `a³ = (3/32)·D·(1+e)` (so `e` is the relative error in `(32/3)a³ = D`), then with
`ε = 4a` one has exactly
`log(1/ε) = (1/3)log(1/D) - (1/3)log 6 - (1/3)log(1+e)`.
For `e = o(1)` the last term is `o(1)`, so `log(1/ε) = Z/3 + O(1)` as used at line 9024.
This is the form that matches the manuscript; the exact theorem
`log_eps_eq_third_log_D` is only the leading-order case `e = 0`. -/
theorem log_eps_eq_third_log_D_of_cubic
    {D a e : ℝ} (hD : 0 < D) (_ha : 0 < a) (he : 0 < e)
    (hrel : a ^ 3 = (3 / 32) * D * (1 + e)) :
    Real.log (1 / (4 * a)) =
      (1 / 3) * Real.log (1 / D) - (1 / 3) * Real.log 6 -
        (1 / 3) * Real.log (1 + e) := by
  have h1e : (0 : ℝ) < 1 + e := by linarith
  have hcube : (4 * a) ^ 3 = 6 * D * (1 + e) := by nlinarith
  have h6D : (0 : ℝ) < 6 * D * (1 + e) := by positivity
  have harg : (1 / (4 * a)) ^ 3 = 1 / (6 * D * (1 + e)) := by
    rw [div_pow, hcube]
    norm_num
  have hstep : Real.log (1 / (4 * a)) = (1 / 3) * Real.log ((1 / (4 * a)) ^ 3) := by
    rw [Real.log_pow]
    ring
  rw [hstep, harg, Real.log_div one_ne_zero (ne_of_gt h6D), Real.log_one,
    Real.log_mul (ne_of_gt (by positivity : (0 : ℝ) < 6 * D)) (ne_of_gt h1e),
    Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) (ne_of_gt hD),
    Real.log_div one_ne_zero (ne_of_gt hD), Real.log_one]
  ring

/-! ## 5. The missing tube-gap hypothesis of the frozen `HasSlowAccumulatedEstimate`

The manuscript fixes the interior-estimate buffer `C₁` in the constants order (line 5337) and
requires the gap `L(1-√q_+) > d + C_1` (line 5815) so that the enlarged tube
`l_{j+1} + C₁ √λ_j` lies inside the block-`j` domain `R_j`.  The frozen Lean statement
`HasSlowAccumulatedEstimate` (`GenericTypeI/Statements/Section09.lean`) quantifies `C₁`
universally and contains no such gap.  The lemmas below show that the gap is exactly what
transfers the hypotheses' source information (available on `R (k-1)`) to the conclusion tube. -/

/-- `MetricRelC0CloseToReference` contains source containment as its first conjunct
(manuscript lines 5389, 5514). -/
theorem metricRelC0CloseToReference_source
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
    {quot : CylinderQuotient}
    {g : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M}
    {Φ : CylQuotientChart M quot} {gstar : SmoothRiemannianMetric CylModel Cyl}
    {K : Set Cyl} {η : ℝ}
    (h : MetricRelC0CloseToReference g Φ gstar K η) :
    K ⊆ Φ.source := h.1

/-- The block-schedule identity `√(λ_k) = √q √(λ_{k-1})` for `k ≥ 1`. -/
theorem schedule_sqrt_lam
    {q : ℝ} (hq : 0 < q) {lam : ℕ → ℝ} (hlam : ∀ j : ℕ, lam j = q ^ j)
    {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (lam k) = Real.sqrt q * Real.sqrt (lam (k - 1)) := by
  have hkq : lam k = q * lam (k - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub, hlam (m + 1), hlam m, pow_succ]
    ring
  rw [hkq, Real.sqrt_mul hq.le]

/-- **Repair of the frozen statement: the gap `L(1-√q) > C₁ + d` puts the conclusion tube
inside the block-`(k-1)` domain `R (k-1)`.**  This is exactly the manuscript's line 5815--5816
(`L(1-√q_+) > d + C_1`). -/
theorem targetTube_subset_blockR_of_gap
    {a ε qm qp q B₀ d C₁ : ℝ} {nbl k : ℕ} {lam l R t : ℕ → ℝ}
    (hs : IsSlowBlockSchedule a ε qm qp q B₀ d nbl lam l R t)
    (hk : 1 ≤ k)
    (hgap : Real.sqrt (8 * Real.log (1 / ε)) * (1 - Real.sqrt q) > C₁ + d) :
    ∀ w : Cyl, |w.2| ≤ l k + C₁ * Real.sqrt (lam (k - 1)) → |w.2| < R (k - 1) := by
  rcases hs with ⟨_ha, _ha10, _hε0, _hε1, hqm0, hqmq, _hqqp, _hqp1, _hB₀, _hd,
    _hqpow, hlam, _ht, hl, hR, _hRpos, _hRl⟩
  have hq : 0 < q := lt_of_lt_of_le hqm0 hqmq
  have hs0 : 0 < Real.sqrt (lam (k - 1)) := by
    have : 0 < lam (k - 1) := by rw [hlam]; positivity
    exact Real.sqrt_pos.2 this
  have hsqrt := schedule_sqrt_lam hq hlam hk
  have hlk : l k = B₀ + Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q *
      Real.sqrt (lam (k - 1)) := by
    rw [hl k, hsqrt]
    ring
  have htarget : l k + C₁ * Real.sqrt (lam (k - 1)) =
      B₀ + (Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q + C₁) *
        Real.sqrt (lam (k - 1)) := by
    rw [hlk]
    ring
  have hRk : R (k - 1) = B₀ + (Real.sqrt (8 * Real.log (1 / ε)) - d) *
      Real.sqrt (lam (k - 1)) := hR (k - 1)
  have hLd : Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q + C₁ <
      Real.sqrt (8 * Real.log (1 / ε)) - d := by
    have hexp : Real.sqrt (8 * Real.log (1 / ε)) * (1 - Real.sqrt q) =
        Real.sqrt (8 * Real.log (1 / ε)) -
          Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q := by ring
    have hgap' := hgap
    rw [hexp] at hgap'
    linarith
  intro w hw
  rw [htarget] at hw
  rw [hRk]
  have hstep : B₀ + (Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q + C₁) *
        Real.sqrt (lam (k - 1)) <
      B₀ + (Real.sqrt (8 * Real.log (1 / ε)) - d) * Real.sqrt (lam (k - 1)) := by
    nlinarith [mul_lt_mul_of_pos_right hLd hs0]
  linarith

/-- **Stress test: without the gap the conclusion tube leaves `R (k-1)` at an explicit point.**
If `L(1-√q) ≤ C₁ + d`, then for every base point `w₀ : Cyl` the point
`(w₀.1, l k + C₁ √(λ_{k-1}))` lies in the conclusion tube `|x| ≤ l k + C₁ √(λ_{k-1})` but
outside the block-`(k-1)` ball `|x| < R (k-1)`, on which the hypotheses of
`HasSlowAccumulatedEstimate` provide source containment. -/
theorem targetTube_point_outside_blockR
    {a ε qm qp q B₀ d C₁ : ℝ} {nbl k : ℕ} {lam l R t : ℕ → ℝ}
    (hs : IsSlowBlockSchedule a ε qm qp q B₀ d nbl lam l R t)
    (hk : 1 ≤ k) (hC₁ : 0 ≤ C₁)
    (hgapfail : Real.sqrt (8 * Real.log (1 / ε)) * (1 - Real.sqrt q) ≤ C₁ + d)
    (w₀ : Cyl) :
    |(w₀.1, l k + C₁ * Real.sqrt (lam (k - 1))).2| ≤
        l k + C₁ * Real.sqrt (lam (k - 1)) ∧
      ¬ |(w₀.1, l k + C₁ * Real.sqrt (lam (k - 1))).2| < R (k - 1) := by
  rcases hs with ⟨_ha, _ha10, _hε0, _hε1, hqm0, hqmq, _hqqp, _hqp1, hB₀, _hd,
    _hqpow, hlam, _ht, hl, hR, _hRpos, _hRl⟩
  have hq : 0 < q := lt_of_lt_of_le hqm0 hqmq
  have hs0 : 0 < Real.sqrt (lam (k - 1)) := by
    have : 0 < lam (k - 1) := by rw [hlam]; positivity
    exact Real.sqrt_pos.2 this
  have hsqrt := schedule_sqrt_lam hq hlam hk
  have hlk : l k = B₀ + Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q *
      Real.sqrt (lam (k - 1)) := by
    rw [hl k, hsqrt]
    ring
  have htarget : l k + C₁ * Real.sqrt (lam (k - 1)) =
      B₀ + (Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q + C₁) *
        Real.sqrt (lam (k - 1)) := by
    rw [hlk]
    ring
  have hRk : R (k - 1) = B₀ + (Real.sqrt (8 * Real.log (1 / ε)) - d) *
      Real.sqrt (lam (k - 1)) := hR (k - 1)
  have hnonneg : 0 ≤ Real.sqrt (8 * Real.log (1 / ε)) := Real.sqrt_nonneg _
  have hx0 : 0 ≤ l k + C₁ * Real.sqrt (lam (k - 1)) := by
    rw [htarget]
    have hprod : 0 ≤ Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q *
        Real.sqrt (lam (k - 1)) :=
      mul_nonneg (mul_nonneg hnonneg (Real.sqrt_nonneg _)) hs0.le
    nlinarith
  have hLd : Real.sqrt (8 * Real.log (1 / ε)) - d ≤
      Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q + C₁ := by
    have hexp : Real.sqrt (8 * Real.log (1 / ε)) * (1 - Real.sqrt q) =
        Real.sqrt (8 * Real.log (1 / ε)) -
          Real.sqrt (8 * Real.log (1 / ε)) * Real.sqrt q := by ring
    have hgap' := hgapfail
    rw [hexp] at hgap'
    linarith
  have hRle : R (k - 1) ≤ l k + C₁ * Real.sqrt (lam (k - 1)) := by
    rw [htarget, hRk]
    nlinarith [mul_le_mul_of_nonneg_right hLd hs0.le]
  constructor
  · change |l k + C₁ * Real.sqrt (lam (k - 1))| ≤ l k + C₁ * Real.sqrt (lam (k - 1))
    rw [abs_of_nonneg hx0]
  · intro hlt
    change |l k + C₁ * Real.sqrt (lam (k - 1))| < R (k - 1) at hlt
    rw [abs_of_nonneg hx0] at hlt
    exact absurd hlt (not_lt.mpr hRle)

/-! ## 6. An explicit block schedule satisfying every field of the frozen
`IsSlowBlockSchedule` but violating the tube gap

`IsSlowBlockSchedule` does not mention `C₁` at all.  The following concrete instance (with
`ε = q = 1/4`, `nbl = 1`, `d = 1`) fails `L(1-√q) > C₁ + d` for `C₁ = 10`, so the conclusion
tube of `HasSlowAccumulatedEstimate` strictly exceeds `R 0`. -/

/-- The toy `λ_j = (1/4)^j`. -/
def toyLam (j : ℕ) : ℝ := (1 / 4 : ℝ) ^ j

/-- The toy `t_j = 1 - λ_j`. -/
def toyT (j : ℕ) : ℝ := 1 - toyLam j

/-- The toy `L = √(8 log 4)`. -/
noncomputable def toyL0 : ℝ := Real.sqrt (8 * Real.log 4)

/-- The toy `l_j = L √(λ_j)` (with `B₀ = 0`). -/
noncomputable def toyLfun (j : ℕ) : ℝ := 0 + toyL0 * Real.sqrt (toyLam j)

/-- The toy `R_j = (L - 1) √(λ_j)` (with `B₀ = 0`, `d = 1`). -/
noncomputable def toyRfun (j : ℕ) : ℝ := 0 + (toyL0 - 1) * Real.sqrt (toyLam j)

/-- **The toy schedule satisfies the frozen `IsSlowBlockSchedule`.** -/
theorem toy_schedule :
    IsSlowBlockSchedule (1 / 16) (1 / 4) (1 / 4) (1 / 4) (1 / 4) 0 1 1
      toyLam toyLfun toyRfun toyT := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [toyLam]
  · intro j
    rfl
  · intro j
    rfl
  · intro j
    simp only [toyLfun, toyL0]
    norm_num
  · intro j
    simp only [toyRfun, toyL0]
    norm_num
  · intro j
    have hL1 : 1 < toyL0 := by
      have hlog : (1 : ℝ) < Real.log 4 := by
        have h := Real.log_two_gt_d9
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
        linarith
      have hsq : (1 : ℝ) ^ 2 < 8 * Real.log 4 := by
        nlinarith
      have h := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2 hsq
      simpa [toyL0] using h
    have hfac : 0 < toyL0 - 1 := by linarith
    have hlam : 0 < toyLam j := by
      unfold toyLam
      positivity
    have hs : 0 < Real.sqrt (toyLam j) := Real.sqrt_pos.2 hlam
    simpa [toyRfun] using mul_pos hfac hs
  · intro j
    have hlam : 0 < toyLam j := by
      unfold toyLam
      positivity
    have hs : 0 < Real.sqrt (toyLam j) := Real.sqrt_pos.2 hlam
    have hlt : (toyL0 - 1) * Real.sqrt (toyLam j) < toyL0 * Real.sqrt (toyLam j) := by
      nlinarith
    simpa [toyRfun, toyLfun] using hlt

/-- `toyL0 < 22`. -/
theorem toyL0_lt : toyL0 < 22 := by
  have hlog : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  rw [toyL0, Real.sqrt_lt (by positivity) (by norm_num)]
  nlinarith

/-- **The toy schedule fails the tube gap for `C₁ = 10`, `d = 1`.**
Since `L < 22` and `√(1/4) = 1/2`, `L (1 - √q) < 11 = C₁ + d`. -/
theorem toy_schedule_gap_fails :
    ¬ (Real.sqrt (8 * Real.log (1 / (1 / 4))) * (1 - Real.sqrt (1 / 4)) > 10 + 1) := by
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε : (1 / (1 / 4) : ℝ) = 4 := by norm_num
  rw [hε, hsqrt]
  intro h
  have hL := toyL0_lt
  have hLdef : toyL0 = Real.sqrt (8 * Real.log 4) := rfl
  rw [hLdef] at hL
  nlinarith

/-- **Stress test: the toy conclusion tube strictly exceeds `R 0`.**
`l 1 + 10 √(λ_0) = L/2 + 10 > L - 1 = R 0`. -/
theorem toy_target_exceeds_blockR :
    toyRfun 0 < toyLfun 1 + 10 * Real.sqrt (toyLam 0) := by
  have hsqrt : Real.sqrt (toyLam 1) = 1 / 2 := by
    rw [toyLam, pow_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hzero : Real.sqrt (toyLam 0) = 1 := by
    simp [toyLam]
  have hL := toyL0_lt
  rw [toyRfun, toyLfun, hsqrt, hzero]
  norm_num
  linarith


/-! ## 7. The supersolution identity for `F₀` (lines 5594--5603)

The manuscript computes `𝒫F₀/F₀ = b_d/λ + 2(P-α)/D + 4(P-α)x²/D² - 2bx/D ≥ 0` and
attributes the last step to completing the square.  The next theorem proves exactly this
inequality from the two structural hypotheses `α < P` and `|b| ≤ b₀/√λ`; this is the
mathematical content of the barrier. -/

/-- **Certificate: the square completion of the `F₀` computation (lines 5599--5603).**
For `A = P - α > 0`, `D > 0`, `λ > 0` and `b² ≤ b₀²/λ`,
`b₀²/(4Aλ) + 2A/D + 4Ax²/D² - 2bx/D ≥ 0`. -/
theorem barrier_completing_square
    {A D lam b b₀ x : ℝ} (hA : 0 < A) (hD : 0 < D) (hlam : 0 < lam)
    (hb : b ^ 2 ≤ b₀ ^ 2 / lam) :
    0 ≤ b₀ ^ 2 / (4 * A * lam) + 2 * A / D + 4 * A * x ^ 2 / D ^ 2 - 2 * b * x / D := by
  have hb' : b ^ 2 * lam ≤ b₀ ^ 2 := (le_div_iff₀ hlam).mp hb
  have hkey : 0 ≤ (4 * A * x - b * D) ^ 2 * lam +
      D ^ 2 * (b₀ ^ 2 - b ^ 2 * lam) + 8 * A ^ 2 * D * lam := by
    have h1 : 0 ≤ (4 * A * x - b * D) ^ 2 * lam :=
      mul_nonneg (sq_nonneg _) hlam.le
    have h2 : 0 ≤ D ^ 2 * (b₀ ^ 2 - b ^ 2 * lam) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have h3 : 0 ≤ 8 * A ^ 2 * D * lam := by positivity
    linarith
  have hpos : 0 < 4 * A * D ^ 2 * lam := by positivity
  have hdiv : 0 ≤ ((4 * A * x - b * D) ^ 2 * lam +
      D ^ 2 * (b₀ ^ 2 - b ^ 2 * lam) + 8 * A ^ 2 * D * lam) / (4 * A * D ^ 2 * lam) :=
    div_nonneg hkey hpos.le
  have heq : ((4 * A * x - b * D) ^ 2 * lam +
      D ^ 2 * (b₀ ^ 2 - b ^ 2 * lam) + 8 * A ^ 2 * D * lam) / (4 * A * D ^ 2 * lam) =
      b₀ ^ 2 / (4 * A * lam) + 2 * A / D + 4 * A * x ^ 2 / D ^ 2 - 2 * b * x / D := by
    field_simp
    ring
  rwa [heq] at hdiv

/-- **Certificate: the `F₀` square completion with the manuscript's `b_d`.**
Since `P - α ≥ P - 101/100` for `α ≤ 101/100`, the manuscript's coefficient
`b_d = b₀²/(4(P-1.01))` dominates `b₀²/(4(P-α))`; hence the displayed `𝒫F₀/F₀ ≥ 0` holds
with the manuscript's `b_d`. -/
theorem paper_F0_completing_square
    {b₀ b x D lam α : ℝ} (hα : α ≤ 101 / 100) (hD : 0 < D) (hlam : 0 < lam)
    (hb : b ^ 2 ≤ b₀ ^ 2 / lam) :
    0 ≤ b₀ ^ 2 / (4 * (6 / 5 - 101 / 100) * lam) + 2 * (6 / 5 - α) / D +
      4 * (6 / 5 - α) * x ^ 2 / D ^ 2 - 2 * b * x / D := by
  have hA : 0 < 6 / 5 - α := by linarith
  have hbase := barrier_completing_square (A := 6 / 5 - α) (x := x) hA hD hlam hb
  have hden : 0 < 4 * (6 / 5 - α) * lam := by positivity
  have hden' : 0 < 4 * (6 / 5 - 101 / 100) * lam := by positivity
  have hcmp : 6 / 5 - 101 / 100 ≤ 6 / 5 - α := by linarith
  have hmono : b₀ ^ 2 / (4 * (6 / 5 - α) * lam) ≤
      b₀ ^ 2 / (4 * (6 / 5 - 101 / 100) * lam) := by
    rw [div_le_div_iff₀ hden hden']
    nlinarith [sq_nonneg b₀, hlam.le, hcmp, mul_nonneg (sq_nonneg b₀) hlam.le]
  linarith

/-! ## 8. Exponent certificates for `thm:slow-fixed-test` (lines 8608--8616)

With `β = 49/100` and `η = 1/1000`, the backward transport gives
`exp((1/2+η)(r+2)²/4) v^{1-4β} ≤ C v^{-3/4}` since `r² = log v`. -/

/-- **Certificate: the transport exponent of `thm:slow-fixed-test`.** -/
theorem transport_exponent :
    (1 / 2 + 1 / 1000) / 4 + (1 - 4 * (49 / 100)) ≤ -(3 / 4 : ℝ) := by
  norm_num

/-- **Certificate: the strict entropy-radius gap of `lem:slow-good-slice`**
(`(1-3η)² · 15.998 > 15.99` for `η = 10^{-5}`). -/
theorem entropy_radius_gap :
    (1599 / 100 : ℝ) < (1 - 3 * (1 / 100000)) ^ 2 * (16 - 4 * (1 / 2000)) := by
  norm_num

/-- **Certificate: `16 - 4η > 15.99` for every `η < 1/400`.** -/
theorem entropy_radius_eta {η : ℝ} (hη : η < 1 / 400) :
    (1599 / 100 : ℝ) < 16 - 4 * η := by
  nlinarith

/-- **Certificate: the `λ_*` gain `(d₀ - b_tot)/2 = 13/50` is positive.** -/
theorem lambdaStar_gain :
    (0 : ℝ) < (33 / 20 - 113 / 100) / 2 := by
  norm_num


/-! ## 9. Two further quantifier defects of the frozen statements

The manuscript fixes `p = 11/10` and the collar buffer `C₁` in the constants order
(line 5335) and then requires the gap `L(1-√q_+) > d + C₁` (line 5815) and the block
duration condition `1-q < κ` (line 5376).  The frozen `IsSlowBlockSchedule` and
`HasSlowAccumulatedEstimate` do not carry these restrictions: `p`, `C₁` are universally
quantified and `q` only satisfies `qm ≤ q ≤ qp < 1`.  The following certificates record the
constants that the proof actually needs. -/

/-- **Certificate: the manuscript's `p = 11/10` is below the lateral constant `β₁ = 57/50`.**
The lateral barrier needs `β₁ > b_r`, and `b_r ≥ p` because the reaction is `p(1+Ca)/λ`. -/
theorem paper_p_lt_beta1 :
    (11 / 10 : ℝ) < 57 / 50 := by
  norm_num

/-- **Stress test: `β₁ > p` fails for large `p`**, so the frozen `∀ p > 0` is not the
manuscript's quantifier (`p = 11/10`). -/
theorem exists_p_breaking_lateral_condition :
    ¬ ∀ p : ℝ, 0 < p → p < 57 / 50 := by
  intro h
  have := h 2 (by norm_num)
  norm_num at this

/-- **Certificate: the manuscript's `q_+ < 1` makes the nonconstant lateral gain strictly
positive** (already `kappa_axial_gain_pos`), while the constant-term gain uses the stronger
bound `8κ₁/(1+u) > β₁`; both are stated at lines 5634--5641. -/
theorem both_lateral_gains :
    (57 / 50 : ℝ) < 8 * (6 / 25) / (1 + 1 / 10) ∧
      ∀ qp : ℝ, 0 < qp → qp < 1 →
        (0 : ℝ) < 1 / (1 + (1 / 10) * qp) - 1 / (1 + 1 / 10) := by
  refine ⟨kappa_constant_gain, ?_⟩
  intro qp h0 h1
  exact kappa_axial_gain_pos h0 h1


/-- **Purely algebraic stress test: the containment forces an explicit `ε` threshold.**
With `q, q_+ ≥ 99/100`, `d = 4` (admissible with `D = 1`), `C₁ = 1`, `u = 1/10`, the
final-time containment of lines 5579--5582 forces `L > 6293`, i.e.
`log(1/ε) = L²/8 > 4.95 · 10^6` and `ε < e^{-4.95·10^6}`.  This quantifies the threshold
that the manuscript's "when `ε` is small" supplies; it is not a counterexample to the
manuscript's claim, and the sharpened constants give `L > 13206`, `ε < e^{-2.18·10^7}`. -/
theorem containment_forces_L_gt_6293
    {L q qp : ℝ} (hL : 2 ≤ L) (hq : 0 < q) (hq1 : q < 1) (hq99 : 99 / 100 ≤ q)
    (hqp99 : 99 / 100 ≤ qp)
    (h : (L + 1 / Real.sqrt q) * Real.sqrt (1 + (1 / 10) * qp) ≤
        (L - 4 - 1) * Real.sqrt (1 + 1 / 10)) :
    6293 < L := by
  have hL5 : 5 < L := by
    by_contra hle
    have hle' : L ≤ 5 := not_lt.mp hle
    have hnonpos : (L - 5) * Real.sqrt (1 + 1 / 10 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hpos : 0 < (L + 1 / Real.sqrt q) * Real.sqrt (1 + (1 / 10) * qp) := by
      apply mul_pos
      · have : 0 < 1 / Real.sqrt q := by
          rw [one_div]
          positivity
        linarith
      · exact Real.sqrt_pos.2 (by nlinarith)
    linarith
  have hsqrtq_pos : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hsqrtq_le : Real.sqrt q ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hq1.le
  have hinv : 1 ≤ 1 / Real.sqrt q := by
    rw [le_div_iff₀ hsqrtq_pos]
    simpa using hsqrtq_le
  have hroot_lb : (1.048 : ℝ) < Real.sqrt (1 + (1 / 10) * qp) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  have hroot_ub : Real.sqrt (1 + 1 / 10 : ℝ) < 1.049 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have h1 : (L + 1) * 1.048 < (L + 1 / Real.sqrt q) * Real.sqrt (1 + (1 / 10) * qp) := by
    have hL1 : 0 < L + 1 := by linarith
    have h2 : (L + 1) * 1.048 < (L + 1) * Real.sqrt (1 + (1 / 10) * qp) :=
      mul_lt_mul_of_pos_left hroot_lb hL1
    have h3 : (L + 1) * Real.sqrt (1 + (1 / 10) * qp) ≤
        (L + 1 / Real.sqrt q) * Real.sqrt (1 + (1 / 10) * qp) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      linarith
    linarith
  have h2 : (L - 5) * Real.sqrt (1 + 1 / 10 : ℝ) < (L - 5) * 1.049 :=
    mul_lt_mul_of_pos_left hroot_ub (by linarith)
  have h3 : (L + 1) * 1.048 < (L - 5) * 1.049 := by linarith
  nlinarith

end Sec09Audit

end GenericTypeI
