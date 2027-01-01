/-
Copyright (c) 2026 GenericTypeI project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import DifferentialGeometry.Analysis.Integration.Gaussian.Moment

/-!
# The Gaussian measure on `ℝ`, the drift Laplacian, and monic Hermite polynomials

This file formalizes the one-dimensional Gaussian tools used in Sections 6--15 and Appendix E
of the manuscript: the Ricci-flow Gaussian measure
`dγ(x) = (4π)^(-1/2) exp(-x²/4) dx` (variance `2`), the drift (Ornstein--Uhlenbeck) operator
`L u = u'' - (x/2) u'`, the monic Hermite polynomials for variance `2`,
Gaussian integration by parts, and the weighted-line identity
`Δ_f(u'') = (2 f'' - μ) u'' + f''' u'`.

The monic Hermite polynomials are defined by the three-term recurrence
`H_{k+2} = X H_{k+1} - 2(k+1) H_k`, with `H_0 = 1`, `H_1 = X`.  This is the variance-`2`
normalization used in the manuscript (for example `H_2 = x² - 2`, `H_3 = x³ - 6x`),
not Mathlib's probabilists' Hermite polynomials, which are normalized for variance `1`.
The recurrence and the identities are those of the manuscript at lines 158, 246 and 364.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Gaussian

/-! ### The Gaussian measure and its density -/

/-- The density of the Ricci-flow Gaussian measure on `ℝ` with variance `2`:
`(4π)^(-1/2) exp(-x²/4)`.  This is the normalization used at manuscript lines 1082--1091
(`f̄(x) = x²/4 + log 2` on `ℝ × S²(√2)`). -/
def rfGaussianDensity (x : ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 4)

lemma measurable_rfGaussianDensity : Measurable rfGaussianDensity := by
  unfold rfGaussianDensity
  fun_prop

lemma rfGaussianDensity_nonneg (x : ℝ) : 0 ≤ rfGaussianDensity x := by
  unfold rfGaussianDensity
  positivity

/-- The same density written with `exp (-(1/4) x²)`, the form produced by the Gaussian
integrability lemmas. -/
lemma rfGaussianDensity_eq (x : ℝ) :
    rfGaussianDensity x =
      (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
  rw [rfGaussianDensity]
  congr 2
  ring

/-- The Ricci-flow Gaussian measure on `ℝ`, with mean `0` and variance `2`. -/
def rfGaussianMeasure : Measure ℝ := ProbabilityTheory.gaussianReal 0 (2 : NNReal)

instance : IsProbabilityMeasure rfGaussianMeasure := by
  rw [rfGaussianMeasure]
  infer_instance

lemma gaussianPDFReal_zero_two (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 (2 : NNReal) x = rfGaussianDensity x := by
  rw [ProbabilityTheory.gaussianPDFReal_def, rfGaussianDensity]
  beta_reduce
  have h4 : (2 : ℝ) * Real.pi * 2 = 4 * Real.pi := by ring
  simp only [NNReal.coe_ofNat]
  rw [h4, Real.sqrt_eq_rpow]
  rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
  have hexp : -(x - 0) ^ 2 / (2 * (2 : ℝ)) = -x ^ 2 / 4 := by ring
  rw [hexp]
  congr 2
  ring

/-- The Gaussian measure has the density `(4π)^(-1/2) exp(-x²/4)` with respect to
Lebesgue measure. -/
lemma rfGaussianMeasure_eq_withDensity :
    rfGaussianMeasure =
      volume.withDensity (fun x => ENNReal.ofReal (rfGaussianDensity x)) := by
  rw [rfGaussianMeasure,
    gaussianReal_of_var_ne_zero 0 (by norm_num : (2 : NNReal) ≠ 0)]
  simp only [gaussianPDF_def]
  congr 1
  funext x
  rw [gaussianPDFReal_zero_two]

/-- Integration against the Gaussian measure is integration against its density. -/
lemma integral_rfGaussian_eq_integral_density (f : ℝ → ℝ) :
    (∫ x, f x ∂rfGaussianMeasure) = ∫ x, f x * rfGaussianDensity x := by
  rw [rfGaussianMeasure,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (2 : NNReal) ≠ 0)]
  apply integral_congr_ae
  filter_upwards with x
  rw [gaussianPDFReal_zero_two, smul_eq_mul]
  ring

/-! ### The drift Laplacian and the Ornstein--Uhlenbeck operator -/

/-- The drift Laplacian `Δ_f u = u'' - f' u'` on `ℝ` (manuscript line 29152, where
`Δ_f u = u'' - f' u'`). -/
def driftLaplacian (f u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv u) x - deriv f x * deriv u x

/-- The Ornstein--Uhlenbeck operator `L u = u'' - (x/2) u'`, the drift Laplacian for the
Ricci-flow Gaussian potential `f(x) = x²/4 + log 2` (so `f' = x/2`; manuscript line 29152). -/
def ouOperator (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv u) x - (x / 2) * deriv u x

/-! ### Monic Hermite polynomials for variance `2` -/

/-- The `k`-th monic Hermite polynomial for variance `2`, defined by the recurrence
`H_{k+2} = X H_{k+1} - 2(k+1) H_k`, `H_0 = 1`, `H_1 = X`.  This is the normalization of the
manuscript (lines 158, 246, 364): `H_2 = x² - 2`, `H_3 = x³ - 6x`, `H_4 = x⁴ - 12x² + 12`. -/
noncomputable def rfHermite : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 =>
      (Polynomial.X : Polynomial ℝ) * rfHermite (k + 1) -
        Polynomial.C (2 * (k + 1) : ℝ) * rfHermite k

@[simp] lemma rfHermite_zero : rfHermite 0 = 1 := rfl

@[simp] lemma rfHermite_one : rfHermite 1 = Polynomial.X := rfl

lemma rfHermite_add_two (k : ℕ) :
    rfHermite (k + 2) =
      (Polynomial.X : Polynomial ℝ) * rfHermite (k + 1) -
        Polynomial.C (2 * (k + 1) : ℝ) * rfHermite k := rfl

lemma rfHermite_two : rfHermite 2 = Polynomial.X ^ 2 - Polynomial.C (2 : ℝ) := by
  apply Polynomial.funext
  intro x
  simp [rfHermite_add_two]
  ring

lemma rfHermite_three :
    rfHermite 3 = Polynomial.X ^ 3 - Polynomial.C (6 : ℝ) * Polynomial.X := by
  apply Polynomial.funext
  intro x
  simp [rfHermite_add_two]
  ring

lemma rfHermite_four :
    rfHermite 4 = Polynomial.X ^ 4 - Polynomial.C (12 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (12 : ℝ) := by
  apply Polynomial.funext
  intro x
  simp [rfHermite_add_two]
  ring

/-- The recurrence written with `H_{k+1}` and `H_{k-1}`, valid for `k ≥ 1`. -/
lemma rfHermite_succ_eq_of_pos {k : ℕ} (hk : 0 < k) :
    rfHermite (k + 1) = (Polynomial.X : Polynomial ℝ) * rfHermite k -
      Polynomial.C (2 * k : ℝ) * rfHermite (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  simp [rfHermite_add_two]

lemma rfHermite_monic_natDegree (k : ℕ) :
    (rfHermite k).Monic ∧ (rfHermite k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      rw [rfHermite_add_two]
      have hX : ((Polynomial.X : Polynomial ℝ) * rfHermite (k + 1)).Monic :=
        Polynomial.monic_X.mul h1.1
      have hdegX :
          ((Polynomial.X : Polynomial ℝ) * rfHermite (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ℝ)) h1.1.ne_zero,
          Polynomial.natDegree_X, h1.2]
        omega
      have hdegC :
          (Polynomial.C (2 * (k + 1) : ℝ) * rfHermite k).natDegree = k := by
        rw [Polynomial.natDegree_C_mul (p := rfHermite k) (by positivity), h0.2]
      have hCne : Polynomial.C (2 * (k + 1) : ℝ) * rfHermite k ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr (by positivity)) h0.1.ne_zero
      have hXne : (Polynomial.X : Polynomial ℝ) * rfHermite (k + 1) ≠ 0 :=
        mul_ne_zero Polynomial.X_ne_zero h1.1.ne_zero
      have hlt : (Polynomial.C (2 * (k + 1) : ℝ) * rfHermite k).degree <
          ((Polynomial.X : Polynomial ℝ) * rfHermite (k + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree hCne,
          Polynomial.degree_eq_natDegree hXne, hdegX, hdegC]
        exact_mod_cast (by omega : k < k + 2)
      refine ⟨hX.sub_of_left hlt, ?_⟩
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt ?_]
      · exact hdegX
      · rw [hdegC, hdegX]
        omega

lemma rfHermite_monic (k : ℕ) : (rfHermite k).Monic := (rfHermite_monic_natDegree k).1

lemma rfHermite_natDegree (k : ℕ) : (rfHermite k).natDegree = k :=
  (rfHermite_monic_natDegree k).2

/-! The pointwise derivative lemma used above is proved separately, by strong induction from
the recurrence. -/

lemma hasDerivAt_rfHermite_eval (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (rfHermite (k + 1)).eval y)
      (((k + 1 : ℕ) : ℝ) * (rfHermite k).eval x) x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      have hfun : (fun y : ℝ => (rfHermite 1).eval y) = fun y : ℝ => y := by
        funext y
        simp [rfHermite_one]
      rw [hfun]
      simpa using (hasDerivAt_id' (x := x) : HasDerivAt (fun y : ℝ => y) 1 x)
    | 1 =>
      have hfun : (fun y : ℝ => (rfHermite 2).eval y) = fun y : ℝ => y ^ 2 - 2 := by
        funext y
        rw [rfHermite_two]
        simp
      rw [hfun]
      have hd : HasDerivAt (fun y : ℝ => y ^ 2 - 2) (2 * x) x := by
        have h := ((hasDerivAt_id' (x := x)).pow 2).sub_const 2
        convert h using 1
        ring
      have hval : (2 : ℝ) * x = (((1 + 1 : ℕ) : ℝ)) * (rfHermite 1).eval x := by
        rw [rfHermite_one]
        norm_num
      simpa only [hval] using hd
    | k + 2 =>
      have hfun : (fun y : ℝ => (rfHermite (k + 3)).eval y) =
          fun y : ℝ => y * (rfHermite (k + 2)).eval y -
            (2 * (k + 2) : ℝ) * (rfHermite (k + 1)).eval y := by
        funext y
        have hidx : k + 3 = (k + 1) + 2 := by omega
        rw [hidx, rfHermite_add_two]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C]
        push_cast
        ring
      rw [hfun]
      have h1 : HasDerivAt
          (fun y : ℝ => y * (rfHermite (k + 2)).eval y)
          ((rfHermite (k + 2)).eval x +
            x * (((k + 1 + 1 : ℕ) : ℝ) * (rfHermite (k + 1)).eval x)) x := by
        have h := (hasDerivAt_id' (x := x)).mul (ih (k + 1) (by omega))
        convert h using 1
        push_cast
        ring
      have h2 : HasDerivAt
          (fun y : ℝ => (2 * (k + 2) : ℝ) * (rfHermite (k + 1)).eval y)
          ((2 * (k + 2) : ℝ) * (((k + 1 : ℕ) : ℝ) * (rfHermite k).eval x)) x := by
        exact (ih k (by omega)).const_mul (2 * (k + 2) : ℝ)
      have hderiv := h1.sub h2
      have hrec : (rfHermite (k + 2)).eval x =
          x * (rfHermite (k + 1)).eval x -
            (2 * ((k + 1 : ℕ) : ℝ)) * (rfHermite k).eval x := by
        have hidx : k + 2 = (k + 1) + 1 := by omega
        rw [hidx, rfHermite_succ_eq_of_pos (by omega)]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C]
        norm_num
      have hval : (rfHermite (k + 2)).eval x +
          x * (((k + 1 + 1 : ℕ) : ℝ) * (rfHermite (k + 1)).eval x) -
          (2 * (k + 2) : ℝ) * (((k + 1 : ℕ) : ℝ) * (rfHermite k).eval x) =
          (((k + 2 + 1 : ℕ) : ℝ)) * (rfHermite (k + 2)).eval x := by
        rw [hrec]
        push_cast
        ring
      rw [hval] at hderiv
      convert hderiv using 1

lemma deriv_deriv_rfHermite_eval (k : ℕ) (x : ℝ) :
    deriv (fun y => deriv (fun z => (rfHermite (k + 2)).eval z) y) x =
      (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (rfHermite k).eval x := by
  have h1 : (fun y => deriv (fun z => (rfHermite (k + 2)).eval z) y) =
      fun y => (((k + 2 : ℕ) : ℝ)) * (rfHermite (k + 1)).eval y := by
    funext y
    exact (hasDerivAt_rfHermite_eval (k + 1) y).deriv
  rw [h1]
  simpa only [mul_assoc] using
    ((hasDerivAt_rfHermite_eval k x).const_mul ((k + 2 : ℕ) : ℝ)).deriv

/-- The derivative identity `H_{k+1}' = (k+1) H_k` of the manuscript, stated as
`(rfHermite (k+1)).derivative = (k+1) • rfHermite k`. -/
lemma rfHermite_deriv (k : ℕ) :
    (rfHermite (k + 1)).derivative = (k + 1) • rfHermite k := by
  apply Polynomial.funext
  intro x
  rw [← Polynomial.deriv (p := rfHermite (k + 1))]
  rw [show ((k + 1) • rfHermite k).eval x =
      (k + 1 : ℝ) * (rfHermite k).eval x by simp]
  have h := (hasDerivAt_rfHermite_eval k x).deriv
  push_cast at h ⊢
  exact h

/-- The eigenfunction identity `L H_k = -(k/2) H_k` (manuscript line 29152 and the
spectral discussion around lines 158 and 246). -/
lemma ouOperator_rfHermite (k : ℕ) (x : ℝ) :
    ouOperator (fun y => (rfHermite k).eval y) x =
      -((k : ℝ) / 2) * (rfHermite k).eval x := by
  cases k with
  | zero =>
    simp [ouOperator, rfHermite_zero]
  | succ k =>
    cases k with
    | zero =>
      simp [ouOperator, rfHermite_one]
      ring
    | succ m =>
      have hd1 : deriv (fun y => (rfHermite (m + 2)).eval y) x =
          ((m + 2 : ℕ) : ℝ) * (rfHermite (m + 1)).eval x :=
        (hasDerivAt_rfHermite_eval (m + 1) x).deriv
      have hd2 : deriv (fun y => deriv (fun z => (rfHermite (m + 2)).eval z) y) x =
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * (rfHermite m).eval x :=
        deriv_deriv_rfHermite_eval m x
      have hrec : (rfHermite (m + 2)).eval x =
          x * (rfHermite (m + 1)).eval x -
            (2 * ((m + 1 : ℕ) : ℝ)) * (rfHermite m).eval x := by
        have hidx : m + 2 = (m + 1) + 1 := by omega
        rw [hidx, rfHermite_succ_eq_of_pos (by omega)]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C]
        norm_num
      simp only [ouOperator, hd1, hd2]
      rw [hrec]
      push_cast
      ring

/-- A `C¹`-with-polynomial-growth hypothesis for Gaussian integration by parts:
`u` is measurable and `|u x| ≤ C (1 + |x|)^n`.  Every polynomial satisfies it
(`PolynomialGrowth.eval`), and it is exactly what makes the boundary terms
`u v φ` vanish at both ends in the integration-by-parts theorem. -/
def PolynomialGrowth (u : ℝ → ℝ) : Prop :=
  Measurable u ∧ ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + |x|) ^ n

lemma PolynomialGrowth.const (c : ℝ) : PolynomialGrowth (fun _ => c) := by
  refine ⟨measurable_const, 0, |c|, abs_nonneg c, fun x => ?_⟩
  simp

lemma PolynomialGrowth.add {u v : ℝ → ℝ} (hu : PolynomialGrowth u) (hv : PolynomialGrowth v) :
    PolynomialGrowth (fun x => u x + v x) := by
  obtain ⟨hum, n₁, C₁, hC₁, hu⟩ := hu
  obtain ⟨hvm, n₂, C₂, hC₂, hv⟩ := hv
  refine ⟨hum.add hvm, max n₁ n₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun x => ?_⟩
  have hbase : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
  have h1 : (1 + |x|) ^ n₁ ≤ (1 + |x|) ^ max n₁ n₂ :=
    pow_le_pow_right₀ hbase (le_max_left _ _)
  have h2 : (1 + |x|) ^ n₂ ≤ (1 + |x|) ^ max n₁ n₂ :=
    pow_le_pow_right₀ hbase (le_max_right _ _)
  calc |u x + v x| ≤ |u x| + |v x| := abs_add_le _ _
    _ ≤ C₁ * (1 + |x|) ^ n₁ + C₂ * (1 + |x|) ^ n₂ := add_le_add (hu x) (hv x)
    _ ≤ C₁ * (1 + |x|) ^ max n₁ n₂ + C₂ * (1 + |x|) ^ max n₁ n₂ :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hC₁) (mul_le_mul_of_nonneg_left h2 hC₂)
    _ = (C₁ + C₂) * (1 + |x|) ^ max n₁ n₂ := by ring

lemma PolynomialGrowth.mul {u v : ℝ → ℝ} (hu : PolynomialGrowth u) (hv : PolynomialGrowth v) :
    PolynomialGrowth (fun x => u x * v x) := by
  obtain ⟨hum, n₁, C₁, hC₁, hu⟩ := hu
  obtain ⟨hvm, n₂, C₂, hC₂, hv⟩ := hv
  refine ⟨hum.mul hvm, n₁ + n₂, C₁ * C₂, mul_nonneg hC₁ hC₂, fun x => ?_⟩
  calc |u x * v x| = |u x| * |v x| := abs_mul _ _
    _ ≤ (C₁ * (1 + |x|) ^ n₁) * (C₂ * (1 + |x|) ^ n₂) :=
      mul_le_mul (hu x) (hv x) (abs_nonneg _) (mul_nonneg hC₁ (by positivity))
    _ = (C₁ * C₂) * (1 + |x|) ^ (n₁ + n₂) := by ring

lemma PolynomialGrowth.const_mul {u : ℝ → ℝ} (c : ℝ) (hu : PolynomialGrowth u) :
    PolynomialGrowth (fun x => c * u x) := by
  obtain ⟨hum, n, C, hC, hu⟩ := hu
  refine ⟨measurable_const.mul hum, n, |c| * C, mul_nonneg (abs_nonneg c) hC, fun x => ?_⟩
  calc |c * u x| = |c| * |u x| := abs_mul _ _
    _ ≤ |c| * (C * (1 + |x|) ^ n) := mul_le_mul_of_nonneg_left (hu x) (abs_nonneg c)
    _ = (|c| * C) * (1 + |x|) ^ n := by ring

lemma PolynomialGrowth.pow {u : ℝ → ℝ} (hu : PolynomialGrowth u) (n : ℕ) :
    PolynomialGrowth (fun x => u x ^ n) := by
  induction n with
  | zero => simpa using PolynomialGrowth.const 1
  | succ n ih =>
    simpa [pow_succ] using ih.mul hu

lemma measurable_id_real : Measurable (fun x : ℝ => x) := measurable_id

lemma PolynomialGrowth.id : PolynomialGrowth (fun x : ℝ => x) := by
  refine ⟨measurable_id_real, 1, 1, by norm_num, fun x => ?_⟩
  calc |x| ≤ 1 + |x| := le_add_of_nonneg_left zero_le_one
    _ = 1 * (1 + |x|) ^ 1 := by ring

lemma PolynomialGrowth.eval (p : Polynomial ℝ) :
    PolynomialGrowth (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] using
      (PolynomialGrowth.const a).mul (PolynomialGrowth.id.pow n)

lemma integrable_abs_pow_mul_exp_neg_mul_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-b * x ^ 2)) := by
  cases k with
  | zero => simpa using integrable_exp_neg_mul_sq hb
  | succ k =>
    have h := integrable_norm_rpow_mul_exp_neg_mul_sq_norm (V := ℝ) hb
      (p := ((k + 1 : ℕ) : ℝ)) (by positivity)
    refine h.congr ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs]
    rw [show |x|.rpow (↑(k + 1) : ℝ) = |x| ^ (k + 1) from
      Real.rpow_natCast |x| (k + 1)]
    rw [sq_abs]

lemma tendsto_abs_pow_mul_exp_neg_mul_sq_cocompact (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => |x| ^ k * Real.exp (-b * x ^ 2)) (cocompact ℝ) (𝓝 0) := by
  simpa [Real.rpow_natCast] using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb (k : ℝ)

lemma integrable_one_add_abs_pow_mul_exp_neg_mul_sq (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => (1 + |x|) ^ n * Real.exp (-b * x ^ 2)) := by
  have h : (fun x : ℝ => (1 + |x|) ^ n * Real.exp (-b * x ^ 2)) =
      fun x : ℝ => ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * |x| ^ k) * Real.exp (-b * x ^ 2) := by
    funext x
    rw [show 1 + |x| = |x| + 1 by ring, add_pow]
    simp only [one_pow, mul_one, Finset.sum_mul]
    congr 1 with k
    ring
  rw [h]
  exact integrable_finsetSum _ fun k _ => by
    simpa only [mul_assoc] using
      (integrable_abs_pow_mul_exp_neg_mul_sq k hb).const_mul ((n.choose k : ℝ))


lemma tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_cocompact (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => (1 + |x|) ^ n * Real.exp (-b * x ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have h : (fun x : ℝ => (1 + |x|) ^ n * Real.exp (-b * x ^ 2)) =
      fun x : ℝ => ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * |x| ^ k) * Real.exp (-b * x ^ 2) := by
    funext x
    rw [show 1 + |x| = |x| + 1 by ring, add_pow]
    simp only [one_pow, mul_one, Finset.sum_mul]
    congr 1 with k
    ring
  rw [h]
  have hsum := tendsto_finsetSum (Finset.range (n + 1)) fun k _ =>
    (tendsto_abs_pow_mul_exp_neg_mul_sq_cocompact k hb).const_mul ((n.choose k : ℝ))
  simpa [mul_assoc] using hsum

lemma tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_atTop (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => (1 + |x|) ^ n * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  have h := tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_cocompact n hb
  rw [cocompact_eq_atBot_atTop] at h
  exact h.mono_left le_sup_right

lemma tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_atBot (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => (1 + |x|) ^ n * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
  have h := tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_cocompact n hb
  rw [cocompact_eq_atBot_atTop] at h
  exact h.mono_left le_sup_left


lemma PolynomialGrowth.integrable_mul_rfGaussianDensity {u : ℝ → ℝ} (hu : PolynomialGrowth u) :
    Integrable (fun x => u x * rfGaussianDensity x) := by
  obtain ⟨hum, n, C, hC, hu⟩ := hu
  have hbase := integrable_one_add_abs_pow_mul_exp_neg_mul_sq n
    (b := (1 / 4 : ℝ)) (by norm_num)
  have hdens : Integrable (fun x : ℝ => (1 + |x|) ^ n * rfGaussianDensity x) := by
    have h := hbase.const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2))
    simpa [rfGaussianDensity_eq, mul_assoc, mul_left_comm, mul_comm] using h
  refine Integrable.mono' (hdens.const_mul C) ?_ ?_
  · exact (hum.mul measurable_rfGaussianDensity).aestronglyMeasurable
  · filter_upwards with x
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (rfGaussianDensity_nonneg x)]
    calc |u x| * rfGaussianDensity x ≤ (C * (1 + |x|) ^ n) * rfGaussianDensity x :=
        mul_le_mul_of_nonneg_right (hu x) (rfGaussianDensity_nonneg x)
      _ = C * ((1 + |x|) ^ n * rfGaussianDensity x) := by ring

lemma PolynomialGrowth.tendsto_mul_rfGaussianDensity_atTop {u : ℝ → ℝ}
    (hu : PolynomialGrowth u) :
    Tendsto (fun x => u x * rfGaussianDensity x) atTop (𝓝 0) := by
  obtain ⟨_, n, C, hC, hu⟩ := hu
  have hdens : Tendsto (fun x : ℝ => (1 + |x|) ^ n * rfGaussianDensity x) atTop (𝓝 0) := by
    have h := (tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_atTop n
      (b := (1 / 4 : ℝ)) (by norm_num)).const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2))
    simpa [rfGaussianDensity_eq, mul_assoc, mul_left_comm, mul_comm] using h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun x => C * ((1 + |x|) ^ n * rfGaussianDensity x))
    (fun x => norm_nonneg _) (fun x => ?_) ?_
  · simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (rfGaussianDensity_nonneg x)]
    calc |u x| * rfGaussianDensity x ≤ (C * (1 + |x|) ^ n) * rfGaussianDensity x :=
        mul_le_mul_of_nonneg_right (hu x) (rfGaussianDensity_nonneg x)
      _ = C * ((1 + |x|) ^ n * rfGaussianDensity x) := by ring
  · simpa using hdens.const_mul C

lemma PolynomialGrowth.tendsto_mul_rfGaussianDensity_atBot {u : ℝ → ℝ}
    (hu : PolynomialGrowth u) :
    Tendsto (fun x => u x * rfGaussianDensity x) atBot (𝓝 0) := by
  obtain ⟨_, n, C, hC, hu⟩ := hu
  have hdens : Tendsto (fun x : ℝ => (1 + |x|) ^ n * rfGaussianDensity x) atBot (𝓝 0) := by
    have h := (tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_atBot n
      (b := (1 / 4 : ℝ)) (by norm_num)).const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2))
    simpa [rfGaussianDensity_eq, mul_assoc, mul_left_comm, mul_comm] using h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun x => C * ((1 + |x|) ^ n * rfGaussianDensity x))
    (fun x => norm_nonneg _) (fun x => ?_) ?_
  · simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (rfGaussianDensity_nonneg x)]
    calc |u x| * rfGaussianDensity x ≤ (C * (1 + |x|) ^ n) * rfGaussianDensity x :=
        mul_le_mul_of_nonneg_right (hu x) (rfGaussianDensity_nonneg x)
      _ = C * ((1 + |x|) ^ n * rfGaussianDensity x) := by ring
  · simpa using hdens.const_mul C


lemma hasDerivAt_rfGaussianDensity (x : ℝ) :
    HasDerivAt rfGaussianDensity (-(x / 2) * rfGaussianDensity x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 4) (-(x / 2)) x := by
    have h := ((hasDerivAt_id' (x := x)).pow 2).neg.div_const 4
    convert h using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / 4))
      (Real.exp (-x ^ 2 / 4) * (-(x / 2))) x := h1.exp
  have h3 : HasDerivAt
      (fun y : ℝ => (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / 4))
      ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.exp (-x ^ 2 / 4) * (-(x / 2)))) x :=
    h2.const_mul _
  convert h3 using 1
  · funext y
    rw [rfGaussianDensity]
  · rw [rfGaussianDensity]
    ring

theorem integral_deriv_mul_rfGaussianDensity {u v : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (deriv u x) x)
    (hv : ∀ x, HasDerivAt v (deriv v x) x)
    (hupg : PolynomialGrowth u) (hdupg : PolynomialGrowth (deriv u))
    (hvpg : PolynomialGrowth v) (hdvpg : PolynomialGrowth (deriv v)) :
    (∫ x, deriv u x * v x * rfGaussianDensity x) =
      (1 / 2) * (∫ x, x * u x * v x * rfGaussianDensity x) -
        (∫ x, u x * deriv v x * rfGaussianDensity x) := by
  let F : ℝ → ℝ := fun x => u x * v x * rfGaussianDensity x
  let F' : ℝ → ℝ := fun x => deriv u x * v x * rfGaussianDensity x +
    u x * deriv v x * rfGaussianDensity x -
    (x / 2) * (u x * v x * rfGaussianDensity x)
  have hder : ∀ x, HasDerivAt F (F' x) x := by
    intro x
    have hbase := ((hu x).mul (hv x)).mul (hasDerivAt_rfGaussianDensity x)
    convert hbase using 1
    simp only [F', Pi.mul_apply]
    ring
  have h1 : Integrable (fun x => deriv u x * v x * rfGaussianDensity x) := by
    simpa only [mul_assoc] using (hdupg.mul hvpg).integrable_mul_rfGaussianDensity
  have h2 : Integrable (fun x => u x * deriv v x * rfGaussianDensity x) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (hupg.mul hdvpg).integrable_mul_rfGaussianDensity
  have h3 : Integrable (fun x => (x / 2) * (u x * v x * rfGaussianDensity x)) := by
    have hxuv : PolynomialGrowth (fun x : ℝ => x * u x * v x) := by
      simpa only [mul_assoc] using PolynomialGrowth.id.mul (hupg.mul hvpg)
    have h := hxuv.integrable_mul_rfGaussianDensity
    refine (h.const_mul (1 / 2 : ℝ)).congr ?_
    filter_upwards with x
    ring
  have hint : Integrable F' := by
    refine ((h1.add h2).sub h3).congr ?_
    filter_upwards with x
    simp only [F', Pi.add_apply, Pi.sub_apply]
  have hbot : Tendsto F atBot (𝓝 0) := by
    simpa only [F, mul_assoc] using (hupg.mul hvpg).tendsto_mul_rfGaussianDensity_atBot
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa only [F, mul_assoc] using (hupg.mul hvpg).tendsto_mul_rfGaussianDensity_atTop
  have hzero : (∫ x, F' x) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hder hint hbot htop
  have hsplit : (∫ x, F' x) =
      (∫ x, deriv u x * v x * rfGaussianDensity x) +
        (∫ x, u x * deriv v x * rfGaussianDensity x) -
        (∫ x, (x / 2) * (u x * v x * rfGaussianDensity x)) := by
    rw [show F' = ((fun x => deriv u x * v x * rfGaussianDensity x) +
        (fun x => u x * deriv v x * rfGaussianDensity x)) -
        (fun x => (x / 2) * (u x * v x * rfGaussianDensity x)) by
      funext x
      simp only [F', Pi.add_apply, Pi.sub_apply]]
    rw [integral_sub' (h1.add h2) h3, integral_add' h1 h2]
  have hx : (∫ x, (x / 2) * (u x * v x * rfGaussianDensity x)) =
      (1 / 2) * (∫ x, x * u x * v x * rfGaussianDensity x) := by
    rw [show (fun x => (x / 2) * (u x * v x * rfGaussianDensity x)) =
        fun x => (1 / 2) * (x * u x * v x * rfGaussianDensity x) by
      funext x
      ring]
    rw [integral_const_mul]
  have hzero2 : (∫ x, deriv u x * v x * rfGaussianDensity x) +
        (∫ x, u x * deriv v x * rfGaussianDensity x) -
        (∫ x, (x / 2) * (u x * v x * rfGaussianDensity x)) = 0 := by
    rw [← hsplit]
    exact hzero
  calc
    (∫ x, deriv u x * v x * rfGaussianDensity x)
        = ((∫ x, deriv u x * v x * rfGaussianDensity x) +
            (∫ x, u x * deriv v x * rfGaussianDensity x) -
            (∫ x, (x / 2) * (u x * v x * rfGaussianDensity x))) +
          ((∫ x, (x / 2) * (u x * v x * rfGaussianDensity x)) -
            (∫ x, u x * deriv v x * rfGaussianDensity x)) := by ring
    _ = 0 + ((∫ x, (x / 2) * (u x * v x * rfGaussianDensity x)) -
            (∫ x, u x * deriv v x * rfGaussianDensity x)) := by rw [hzero2]
    _ = (1 / 2) * (∫ x, x * u x * v x * rfGaussianDensity x) -
            (∫ x, u x * deriv v x * rfGaussianDensity x) := by
          rw [hx]
          ring


lemma integral_mul_x_rfGaussianDensity {u : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (deriv u x) x)
    (hupg : PolynomialGrowth u) (hdupg : PolynomialGrowth (deriv u)) :
    (∫ x, x * u x * rfGaussianDensity x) =
      2 * (∫ x, deriv u x * rfGaussianDensity x) := by
  have hconst : PolynomialGrowth (fun _ : ℝ => (1 : ℝ)) := PolynomialGrowth.const 1
  have hzero : PolynomialGrowth (fun x : ℝ => deriv (fun _ : ℝ => (1 : ℝ)) x) := by
    rw [deriv_const']
    exact PolynomialGrowth.const 0
  have h := integral_deriv_mul_rfGaussianDensity (u := u) (v := fun _ : ℝ => (1 : ℝ))
    hu (fun x => by simpa using hasDerivAt_const x (1 : ℝ)) hupg hdupg hconst hzero
  simp only [mul_one, deriv_const, mul_zero, zero_mul, integral_zero, sub_zero] at h
  linarith

lemma integral_ouOperator_mul_rfGaussianDensity {u v : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hu1 : PolynomialGrowth (deriv u)) (hu2 : PolynomialGrowth (deriv (deriv u)))
    (hv : ∀ x, HasDerivAt v (deriv v x) x)
    (hv1 : PolynomialGrowth v) (hv2 : PolynomialGrowth (deriv v)) :
    (∫ x, ouOperator u x * v x * rfGaussianDensity x) =
      -(∫ x, deriv u x * deriv v x * rfGaussianDensity x) := by
  have h := integral_deriv_mul_rfGaussianDensity (u := deriv u) (v := v)
    hu hv hu1 hu2 hv1 hv2
  have hA : Integrable (fun x => deriv (deriv u) x * v x * rfGaussianDensity x) := by
    simpa only [mul_assoc] using (hu2.mul hv1).integrable_mul_rfGaussianDensity
  have hB : Integrable (fun x => (x / 2) * (deriv u x * v x * rfGaussianDensity x)) := by
    have hx : PolynomialGrowth (fun x : ℝ => x * deriv u x * v x) := by
      simpa only [mul_assoc] using PolynomialGrowth.id.mul (hu1.mul hv1)
    have h' := hx.integrable_mul_rfGaussianDensity
    refine (h'.const_mul (1 / 2 : ℝ)).congr ?_
    filter_upwards with x
    ring
  have hsplit : (∫ x, ouOperator u x * v x * rfGaussianDensity x) =
      (∫ x, deriv (deriv u) x * v x * rfGaussianDensity x) -
        (∫ x, (x / 2) * (deriv u x * v x * rfGaussianDensity x)) := by
    rw [show (fun x => ouOperator u x * v x * rfGaussianDensity x) =
        (fun x => deriv (deriv u) x * v x * rfGaussianDensity x) -
          (fun x => (x / 2) * (deriv u x * v x * rfGaussianDensity x)) by
      funext x
      simp only [ouOperator, Pi.sub_apply]
      ring]
    rw [integral_sub' hA hB]
  have hx : (∫ x, (x / 2) * (deriv u x * v x * rfGaussianDensity x)) =
      (1 / 2) * (∫ x, x * deriv u x * v x * rfGaussianDensity x) := by
    rw [show (fun x => (x / 2) * (deriv u x * v x * rfGaussianDensity x)) =
        fun x => (1 / 2) * (x * deriv u x * v x * rfGaussianDensity x) by
      funext x
      ring]
    rw [integral_const_mul]
  rw [hsplit, hx]
  linarith


theorem integral_mul_x_rfGaussian {u : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (deriv u x) x)
    (hupg : PolynomialGrowth u) (hdupg : PolynomialGrowth (deriv u)) :
    (∫ x, x * u x ∂rfGaussianMeasure) = 2 * (∫ x, deriv u x ∂rfGaussianMeasure) := by
  rw [integral_rfGaussian_eq_integral_density (fun x => x * u x),
    integral_rfGaussian_eq_integral_density (fun x => deriv u x)]
  exact integral_mul_x_rfGaussianDensity hu hupg hdupg

theorem integral_ouOperator_mul_rfGaussian {u v : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hu1 : PolynomialGrowth (deriv u)) (hu2 : PolynomialGrowth (deriv (deriv u)))
    (hv : ∀ x, HasDerivAt v (deriv v x) x)
    (hv1 : PolynomialGrowth v) (hv2 : PolynomialGrowth (deriv v)) :
    (∫ x, ouOperator u x * v x ∂rfGaussianMeasure) =
      -(∫ x, deriv u x * deriv v x ∂rfGaussianMeasure) := by
  rw [integral_rfGaussian_eq_integral_density (fun x => ouOperator u x * v x),
    integral_rfGaussian_eq_integral_density (fun x => deriv u x * deriv v x)]
  exact integral_ouOperator_mul_rfGaussianDensity hu hu1 hu2 hv hv1 hv2



/-! ### Polynomial integration by parts and Hermite orthogonality -/

lemma hasDerivAt_polynomial_eval (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y => p.eval y) (deriv (fun y => p.eval y) x) x := by
  rw [Polynomial.deriv]
  exact p.hasDerivAt x

lemma hasDerivAt_deriv_polynomial_eval (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (deriv (fun y => p.eval y))
      (deriv (deriv (fun y => p.eval y)) x) x := by
  have h1 : deriv (fun y => p.eval y) = fun y => p.derivative.eval y := by
    funext y
    exact Polynomial.deriv (p := p) (x := y)
  rw [h1]
  have h2 : deriv (fun y => p.derivative.eval y) x = p.derivative.derivative.eval x :=
    Polynomial.deriv (p := p.derivative) (x := x)
  rw [h2]
  exact p.derivative.hasDerivAt x

lemma polynomialGrowth_deriv_eval (p : Polynomial ℝ) :
    PolynomialGrowth (deriv (fun y => p.eval y)) := by
  have h1 : deriv (fun y => p.eval y) = fun y => p.derivative.eval y := by
    funext y
    exact Polynomial.deriv (p := p) (x := y)
  rw [h1]
  exact PolynomialGrowth.eval p.derivative

lemma polynomialGrowth_deriv_deriv_eval (p : Polynomial ℝ) :
    PolynomialGrowth (deriv (deriv (fun y => p.eval y))) := by
  have h1 : deriv (fun y => p.eval y) = fun y => p.derivative.eval y := by
    funext y
    exact Polynomial.deriv (p := p) (x := y)
  have h2 : deriv (deriv (fun y => p.eval y)) =
      fun y => p.derivative.derivative.eval y := by
    rw [h1]
    funext y
    exact Polynomial.deriv (p := p.derivative) (x := y)
  rw [h2]
  exact PolynomialGrowth.eval p.derivative.derivative

lemma integral_ouOperator_mul_polynomial (p q : Polynomial ℝ) :
    (∫ x, ouOperator (fun y => p.eval y) x * q.eval x ∂rfGaussianMeasure) =
      -(∫ x, deriv (fun y => p.eval y) x * deriv (fun y => q.eval y) x
        ∂rfGaussianMeasure) := by
  exact integral_ouOperator_mul_rfGaussian (u := fun y => p.eval y) (v := fun y => q.eval y)
    (hasDerivAt_deriv_polynomial_eval p)
    (polynomialGrowth_deriv_eval p) (polynomialGrowth_deriv_deriv_eval p)
    (hasDerivAt_polynomial_eval q) (PolynomialGrowth.eval q) (polynomialGrowth_deriv_eval q)

lemma integral_rfHermite_zero :
    (∫ x, (rfHermite 0).eval x ∂rfGaussianMeasure) = 1 := by
  simp [rfHermite_zero]

/-- The mean of every positive Hermite polynomial vanishes, `∫ H_k dγ = 0` for `k > 0`. -/
lemma integral_rfHermite_eq_zero_of_pos {k : ℕ} (hk : 0 < k) :
    (∫ x, (rfHermite k).eval x ∂rfGaussianMeasure) = 0 := by
  have h := integral_ouOperator_mul_polynomial (rfHermite k) (1 : Polynomial ℝ)
  have hzero : (∫ x, ouOperator (fun y => (rfHermite k).eval y) x ∂rfGaussianMeasure) = 0 := by
    simpa [Polynomial.deriv] using h
  have hrewrite :
      (∫ x, ouOperator (fun y => (rfHermite k).eval y) x ∂rfGaussianMeasure) =
        -((k : ℝ) / 2) * (∫ x, (rfHermite k).eval x ∂rfGaussianMeasure) := by
    rw [show (fun x => ouOperator (fun y => (rfHermite k).eval y) x) =
        fun x => (-((k : ℝ) / 2)) * (rfHermite k).eval x by
      funext x
      rw [ouOperator_rfHermite]]
    rw [integral_const_mul]
  rw [hrewrite] at hzero
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hk)
  have hk' : (-((k : ℝ) / 2)) ≠ 0 := by
    simp [hk0]
  exact (mul_eq_zero.mp hzero).resolve_left hk'

/-- The two-index recurrence for Hermite norms:
`∫ H_{j+1} H_{k+1} dγ = 2(j+1) ∫ H_j H_k dγ`. -/
lemma integral_rfHermite_mul_succ_succ (j k : ℕ) :
    (∫ x, (rfHermite (j + 1)).eval x * (rfHermite (k + 1)).eval x
        ∂rfGaussianMeasure) =
      2 * (j + 1 : ℝ) *
        (∫ x, (rfHermite j).eval x * (rfHermite k).eval x ∂rfGaussianMeasure) := by
  have h := integral_ouOperator_mul_polynomial (rfHermite (k + 1)) (rfHermite (j + 1))
  have hL :
      (∫ x, ouOperator (fun y => (rfHermite (k + 1)).eval y) x *
          (rfHermite (j + 1)).eval x ∂rfGaussianMeasure) =
        -(((k + 1 : ℕ) : ℝ) / 2) *
          (∫ x, (rfHermite (j + 1)).eval x * (rfHermite (k + 1)).eval x
            ∂rfGaussianMeasure) := by
    rw [show (fun x => ouOperator (fun y => (rfHermite (k + 1)).eval y) x *
          (rfHermite (j + 1)).eval x) =
        fun x => (-(((k + 1 : ℕ) : ℝ) / 2)) *
          ((rfHermite (j + 1)).eval x * (rfHermite (k + 1)).eval x) by
      funext x
      rw [ouOperator_rfHermite]
      ring]
    rw [integral_const_mul]
  have hR :
      (∫ x, deriv (fun y => (rfHermite (k + 1)).eval y) x *
          deriv (fun y => (rfHermite (j + 1)).eval y) x ∂rfGaussianMeasure) =
        (((k + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
          (∫ x, (rfHermite j).eval x * (rfHermite k).eval x ∂rfGaussianMeasure) := by
    rw [show deriv (fun y => (rfHermite (k + 1)).eval y) =
        fun x => (((k + 1 : ℕ) : ℝ)) * (rfHermite k).eval x by
      funext x
      exact (hasDerivAt_rfHermite_eval k x).deriv]
    rw [show deriv (fun y => (rfHermite (j + 1)).eval y) =
        fun x => (((j + 1 : ℕ) : ℝ)) * (rfHermite j).eval x by
      funext x
      exact (hasDerivAt_rfHermite_eval j x).deriv]
    rw [show (fun x => (((k + 1 : ℕ) : ℝ)) * (rfHermite k).eval x *
          ((((j + 1 : ℕ) : ℝ)) * (rfHermite j).eval x)) =
        fun x => (((k + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
          ((rfHermite j).eval x * (rfHermite k).eval x) by
      funext x
      ring]
    rw [integral_const_mul]
  rw [hL, hR] at h
  have hk : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hk] at h
  push_cast at h ⊢
  linarith

/-- Orthogonality and norms of the variance-`2` monic Hermite polynomials:
`∫ H_j H_k dγ = 2^k k! δ_{jk}`. -/
theorem integral_rfHermite_mul_rfGaussian (j k : ℕ) :
    (∫ x, (rfHermite j).eval x * (rfHermite k).eval x ∂rfGaussianMeasure) =
      if j = k then (2 : ℝ) ^ k * k.factorial else 0 := by
  induction k generalizing j with
  | zero =>
    split_ifs with hj
    · subst j
      simp [rfHermite_zero]
    · have hpos : 0 < j := Nat.pos_of_ne_zero hj
      rw [show (fun x => (rfHermite j).eval x * (rfHermite 0).eval x) =
          fun x => (rfHermite j).eval x by
        funext x
        simp [rfHermite_zero]]
      exact integral_rfHermite_eq_zero_of_pos hpos
  | succ k ih =>
    cases j with
    | zero =>
      by_cases h : (0 : ℕ) = k + 1
      · omega
      · rw [show (if (0 : ℕ) = k + 1 then
            (2 : ℝ) ^ (k + 1) * (k + 1).factorial else 0) = 0 by simp]
        rw [show (fun x => (rfHermite 0).eval x *
          (rfHermite (k + 1)).eval x) = fun x => (rfHermite (k + 1)).eval x by
          funext x
          simp [rfHermite_zero]]
        exact integral_rfHermite_eq_zero_of_pos (Nat.succ_pos k)
    | succ j =>
      rw [integral_rfHermite_mul_succ_succ j k, ih j]
      by_cases hjk : j = k
      · subst j
        simp [pow_succ, Nat.factorial_succ]
        ring
      · simp [hjk]

/-! ### The weighted-line identity of Appendix E -/

/-- The weighted-line identity of Appendix E (manuscript lines 29152 and 29220): if
`Δ_f u = u'' - f' u' = -μ u` for `C⁴` functions `f, u`, then
`Δ_f (u'') = (2 f'' - μ) u'' + f''' u'`.  This is obtained by differentiating the
eigenfunction equation twice. -/
theorem driftLaplacian_second_deriv {f u : ℝ → ℝ} {μ : ℝ}
    (hf : ContDiff ℝ 3 f) (hu : ContDiff ℝ 4 u)
    (h : ∀ x, driftLaplacian f u x = -μ * u x) :
    ∀ x, driftLaplacian f (deriv (deriv u)) x =
      (2 * deriv (deriv f) x - μ) * deriv (deriv u) x +
        deriv (deriv (deriv f)) x * deriv u x := by
  let u1 := deriv u
  let u2 := deriv u1
  let u3 := deriv u2
  let u4 := deriv u3
  let f1 := deriv f
  let f2 := deriv f1
  let f3 := deriv f2
  have hu0_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hf0_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hu1_diff : Differentiable ℝ u1 := by
    have h' : ContDiff ℝ 3 (deriv^[1] u) := hu.iterate_deriv' 3 1
    simpa [u1] using h'.differentiable (by norm_num)
  have hu2_diff : Differentiable ℝ u2 := by
    have h' : ContDiff ℝ 2 (deriv^[2] u) := hu.iterate_deriv' 2 2
    simpa [u2, u1] using h'.differentiable (by norm_num)
  have hu3_diff : Differentiable ℝ u3 := by
    have h' : ContDiff ℝ 1 (deriv^[3] u) := hu.iterate_deriv' 1 3
    simpa [u3, u2, u1] using h'.differentiable (by norm_num)
  have hf1_diff : Differentiable ℝ f1 := by
    have h' : ContDiff ℝ 2 (deriv^[1] f) := hf.iterate_deriv' 2 1
    simpa [f1] using h'.differentiable (by norm_num)
  have hf2_diff : Differentiable ℝ f2 := by
    have h' : ContDiff ℝ 1 (deriv^[2] f) := hf.iterate_deriv' 1 2
    simpa [f2, f1] using h'.differentiable (by norm_num)
  have hu1 : ∀ x, HasDerivAt u (u1 x) x := fun x => by
    simpa only [u1] using (hu0_diff.differentiableAt).hasDerivAt
  have hu2 : ∀ x, HasDerivAt u1 (u2 x) x := fun x => by
    simpa only [u2] using (hu1_diff.differentiableAt).hasDerivAt
  have hu3 : ∀ x, HasDerivAt u2 (u3 x) x := fun x => by
    simpa only [u3] using (hu2_diff.differentiableAt).hasDerivAt
  have hf1 : ∀ x, HasDerivAt f (f1 x) x := fun x => by
    simpa only [f1] using (hf0_diff.differentiableAt).hasDerivAt
  have hf2 : ∀ x, HasDerivAt f1 (f2 x) x := fun x => by
    simpa only [f2] using (hf1_diff.differentiableAt).hasDerivAt
  have hu4 : ∀ x, HasDerivAt u3 (u4 x) x := fun x => by
    simpa only [u4] using (hu3_diff.differentiableAt).hasDerivAt
  have hf3 : ∀ x, HasDerivAt f2 (f3 x) x := fun x => by
    simpa only [f3] using (hf2_diff.differentiableAt).hasDerivAt
  have h1 : ∀ x, u3 x - (f2 x * u1 x + f1 x * u2 x) = -μ * u1 x := by
    intro x
    have hder : HasDerivAt (fun y => driftLaplacian f u y)
        (u3 x - (f2 x * u1 x + f1 x * u2 x)) x := by
      exact HasDerivAt.sub (hu3 x) (HasDerivAt.mul (hf2 x) (hu2 x))
    have hder2 : HasDerivAt (fun y => -μ * u y) (-μ * u1 x) x :=
      HasDerivAt.const_mul (-μ) (hu1 x)
    have heq : (fun y => driftLaplacian f u y) = fun y => -μ * u y := funext h
    rw [heq] at hder
    exact hder.unique hder2
  have h2 : ∀ x, u4 x - ((f3 x * u1 x + f2 x * u2 x) +
      (f2 x * u2 x + f1 x * u3 x)) = -μ * u2 x := by
    intro x
    have hder : HasDerivAt (fun y => u3 y - (f2 y * u1 y + f1 y * u2 y))
        (u4 x - ((f3 x * u1 x + f2 x * u2 x) + (f2 x * u2 x + f1 x * u3 x))) x := by
      exact HasDerivAt.sub (hu4 x)
        (HasDerivAt.add (HasDerivAt.mul (hf3 x) (hu2 x))
          (HasDerivAt.mul (hf2 x) (hu3 x)))
    have hder2 : HasDerivAt (fun y => -μ * u1 y) (-μ * u2 x) x :=
      HasDerivAt.const_mul (-μ) (hu2 x)
    have heq : (fun y => u3 y - (f2 y * u1 y + f1 y * u2 y)) = fun y => -μ * u1 y :=
      funext h1
    rw [heq] at hder
    exact hder.unique hder2
  intro x
  have hx := h2 x
  simp only [driftLaplacian]
  change u4 x - f1 x * u3 x =
    (2 * f2 x - μ) * u2 x + f3 x * u1 x
  ring_nf at hx ⊢
  linarith


/-! ### The two-measurement cylinder cancellation identity -/

/-- The algebraic cancellation behind the two-measurement argument of manuscript lines
277--290.  For a probability measure `ρ`, a function `P` with constant `P'' = c`, and
`P̄ = ∫ P dρ`, one has
`∫ (P - P̄)(-P - 2c) dρ = -∫ (P - P̄)² dρ`.  The constant `c` drops out because
`∫ (P - P̄) dρ = 0`; the hypothesis `P'' = c` is what identifies `-P - 2c` with
`DR(P g_S) = -P - 2P''` for a spherical variation. -/
theorem cylinder_cancellation (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (P : ℝ → ℝ) (c Pbar : ℝ)
    (_hP : ∀ x, deriv (deriv P) x = c)
    (hmean : (∫ x, P x ∂ρ) = Pbar)
    (hPint : Integrable P ρ)
    (hP2int : Integrable (fun x => (P x - Pbar) ^ 2) ρ) :
    (∫ x, (P x - Pbar) * (-P x - 2 * c) ∂ρ) =
      -(∫ x, (P x - Pbar) ^ 2 ∂ρ) := by
  have hQint : Integrable (fun x => P x - Pbar) ρ :=
    hPint.sub (integrable_const Pbar)
  have hmeanQ : (∫ x, (P x - Pbar) ∂ρ) = 0 := by
    rw [integral_sub hPint (integrable_const Pbar), hmean]
    simp
  calc
    (∫ x, (P x - Pbar) * (-P x - 2 * c) ∂ρ)
        = ∫ x, (-((P x - Pbar) ^ 2) - (Pbar + 2 * c) * (P x - Pbar)) ∂ρ := by
          apply integral_congr_ae
          filter_upwards with x
          ring
    _ = -(∫ x, (P x - Pbar) ^ 2 ∂ρ) -
          (Pbar + 2 * c) * (∫ x, (P x - Pbar) ∂ρ) := by
          rw [integral_sub (f := fun x => -((P x - Pbar) ^ 2))
            (g := fun x => (Pbar + 2 * c) * (P x - Pbar))
            hP2int.neg (hQint.const_mul (Pbar + 2 * c)), integral_neg,
            integral_const_mul]
    _ = -(∫ x, (P x - Pbar) ^ 2 ∂ρ) := by
          rw [hmeanQ]
          ring

theorem cylinder_cancellation_neg (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (P : ℝ → ℝ) (c Pbar : ℝ)
    (_hP : ∀ x, deriv (deriv P) x = c)
    (hmean : (∫ x, P x ∂ρ) = Pbar)
    (hPint : Integrable P ρ)
    (hP2int : Integrable (fun x => (P x - Pbar) ^ 2) ρ)
    (hnotconst : ¬ ∃ a, P =ᵐ[ρ] fun _ => a) :
    (∫ x, (P x - Pbar) * (-P x - 2 * c) ∂ρ) < 0 := by
  have hEq := cylinder_cancellation ρ P c Pbar _hP hmean hPint hP2int
  have hsq_ne : (∫ x, (P x - Pbar) ^ 2 ∂ρ) ≠ 0 := by
    intro hzero
    have hae : (fun x => (P x - Pbar) ^ 2) =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (P x - Pbar)) hP2int).mp hzero
    have hQae : (fun x => P x - Pbar) =ᵐ[ρ] 0 := by
      filter_upwards [hae] with x hx
      exact sq_eq_zero_iff.mp hx
    have hPae : P =ᵐ[ρ] fun _ => Pbar := by
      filter_upwards [hQae] with x hx
      simp only [Pi.zero_apply] at hx
      linarith
    exact hnotconst ⟨Pbar, hPae⟩
  rw [hEq]
  have : 0 < ∫ x, (P x - Pbar) ^ 2 ∂ρ :=
    lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg (P x - Pbar)) (Ne.symm hsq_ne)
  linarith


theorem cylinder_cancellation_linear (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (Pbar : ℝ) (hmean : (∫ x, x ∂ρ) = Pbar)
    (hint : Integrable (fun x : ℝ => x) ρ)
    (hint2 : Integrable (fun x : ℝ => (x - Pbar) ^ 2) ρ) :
    (∫ x, (x - Pbar) * (-x) ∂ρ) = -(∫ x, (x - Pbar) ^ 2 ∂ρ) := by
  have hP : ∀ x, deriv (deriv (fun x : ℝ => x)) x = 0 := by
    intro x
    simp
  have h := cylinder_cancellation ρ (fun x : ℝ => x) 0 Pbar hP hmean hint hint2
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem cylinder_cancellation_linear_neg (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (Pbar : ℝ) (hmean : (∫ x, x ∂ρ) = Pbar)
    (hint : Integrable (fun x : ℝ => x) ρ)
    (hint2 : Integrable (fun x : ℝ => (x - Pbar) ^ 2) ρ)
    (hnotconst : ¬ ∃ a, (fun x : ℝ => x) =ᵐ[ρ] fun _ => a) :
    (∫ x, (x - Pbar) * (-x) ∂ρ) < 0 := by
  have hP : ∀ x, deriv (deriv (fun x : ℝ => x)) x = 0 := by
    intro x
    simp
  have h := cylinder_cancellation_neg ρ (fun x : ℝ => x) 0 Pbar hP hmean hint hint2 hnotconst
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem cylinder_cancellation_quadratic (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (Pbar : ℝ) (hmean : (∫ x, (x ^ 2 - 2) ∂ρ) = Pbar)
    (hint : Integrable (fun x : ℝ => x ^ 2 - 2) ρ)
    (hint2 : Integrable (fun x : ℝ => (x ^ 2 - 2 - Pbar) ^ 2) ρ) :
    (∫ x, (x ^ 2 - 2 - Pbar) * (-(x ^ 2 - 2) - 4) ∂ρ) =
      -(∫ x, (x ^ 2 - 2 - Pbar) ^ 2 ∂ρ) := by
  have hP : ∀ x, deriv (deriv (fun x : ℝ => x ^ 2 - 2)) x = 2 := by
    intro x
    have h1 : deriv (fun y : ℝ => y ^ 2 - 2) = fun y => 2 * y := by
      funext y
      simp
    rw [h1]
    simp
  have h := cylinder_cancellation ρ (fun x : ℝ => x ^ 2 - 2) 2 Pbar hP hmean hint hint2
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem cylinder_cancellation_quadratic_neg (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (Pbar : ℝ) (hmean : (∫ x, (x ^ 2 - 2) ∂ρ) = Pbar)
    (hint : Integrable (fun x : ℝ => x ^ 2 - 2) ρ)
    (hint2 : Integrable (fun x : ℝ => (x ^ 2 - 2 - Pbar) ^ 2) ρ)
    (hnotconst : ¬ ∃ a, (fun x : ℝ => x ^ 2 - 2) =ᵐ[ρ] fun _ => a) :
    (∫ x, (x ^ 2 - 2 - Pbar) * (-(x ^ 2 - 2) - 4) ∂ρ) < 0 := by
  have hP : ∀ x, deriv (deriv (fun x : ℝ => x ^ 2 - 2)) x = 2 := by
    intro x
    have h1 : deriv (fun y : ℝ => y ^ 2 - 2) = fun y => 2 * y := by
      funext y
      simp
    rw [h1]
    simp
  have h := cylinder_cancellation_neg ρ (fun x : ℝ => x ^ 2 - 2) 2 Pbar hP hmean hint hint2
    hnotconst
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  ring


end DifferentialGeometry.Analysis.Gaussian
