/-
Copyright (c) 2026 GenericTypeI project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section07
public import DGExt.Analysis.Gaussian.Hermite
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Section 7: entropy drop and the cylindrical radius estimate

This file audits the eight Section 7 statements of
`GenericTypeI/Statements/Section07.lean` against `paper/generic-type-i.tex` lines 2567--3672,
and proves the parts of the section that are unconditional real analysis:

* the Gaussian tail estimate used in `lem:extension-L2-defect`
  (`∫_{x ≥ L} (1+x²)^k e^{-x²/4} dx ≤ C_k L^{2k+1} e^{-L²/4}`);
* the abstract weighted-`L²` bound behind the same lemma;
* the entropy-dissipation calculation `W(s₁)-W(s₂)=∫ I` on a shorter window, its
  monotonicity consequence, and the passage from a one-sided dissipation lower bound
  `d_i ≥ c exp(-(1+η)A_i²/4)` to the logarithmic radius comparison
  `(1-ε) 2√(log(1/d_i)) ≤ A_i`;
* the two-sided `max 0` form needed by `prop:instant-radius`.

The geometric inputs needed for the Section 7 conclusions (Perelman's identity for the actual
terminal kernel, the material one-sided trace estimate, the collar extension, the quadratic
rigidity theorem) are **not** formalized in this file.  The unconditional analytic lemmas and the
statement-layer audit definitions are delivered, together with two conditional exact theorems:
`sec07EntropyDropShorterWindowStatement_of_perelman_pointwise` concludes
`Sec07EntropyDropShorterWindowStatement` from explicit non-circular inputs, and
`thmProperEntropyRadius_of_shorterWindow` derives `ThmProperEntropyRadiusStatement` from the
shorter-window statement at `b = log 2`.  The previous circular `Sec07TraceDefectSmall`/
`Sec07RadiusImprovement` reduction remains removed.

## Sources
* Manuscript (`paper/generic-type-i.tex`), Section 7, lines 2636--3672.
* `GenericTypeI/Statements/Section07.lean` for the statement layer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

/-! ## Gaussian tails and weighted `L²` bounds -/

/-- The derivative of `-exp(-b x²)`, used for the Gaussian tail estimate. -/
theorem sec07_hasDerivAt_neg_exp_neg_mul_sq (b x : ℝ) :
    HasDerivAt (fun y : ℝ => - Real.exp (-b * y ^ 2))
      (2 * b * x * Real.exp (-b * x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-2 * b * x) x := by
    have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert h.const_mul (-b) using 1
    ring
  have h2 := h1.exp
  convert h2.neg using 1
  ring

/-- One-sided Gaussian tail: `∫_{x>L} e^{-b x²} dx ≤ e^{-bL²}/(2bL)`.  This is the elementary
integration-by-parts estimate behind the weighted defect tail of `lem:extension-L2-defect`. -/
theorem sec07_integral_Ioi_exp_neg_mul_sq_le (b L : ℝ) (hb : 0 < b) (hL : 0 < L) :
    ∫ x in Ioi L, Real.exp (-b * x ^ 2) ≤
      (1 / (2 * b * L)) * Real.exp (-b * L ^ 2) := by
  have hderiv : ∀ x ∈ Ioi L,
      HasDerivAt (fun y : ℝ => - Real.exp (-b * y ^ 2))
        (2 * b * x * Real.exp (-b * x ^ 2)) x := fun x _ =>
    sec07_hasDerivAt_neg_exp_neg_mul_sq b x
  have hcont : ContinuousWithinAt (fun y : ℝ => - Real.exp (-b * y ^ 2)) (Ici L) L := by
    fun_prop
  have hnonneg : ∀ x ∈ Ioi L, 0 ≤ 2 * b * x * Real.exp (-b * x ^ 2) := by
    intro x hx
    have hx0 : 0 < x := lt_trans hL hx
    positivity
  have hlim : Tendsto (fun y : ℝ => - Real.exp (-b * y ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hdiv : Tendsto (fun y : ℝ => b * y ^ 2) atTop atTop :=
      hsq.const_mul_atTop hb
    have h1 : Tendsto (fun y : ℝ => -(b * y ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hdiv
    have h : Tendsto (fun y : ℝ => Real.exp (-(b * y ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h.neg
  have hFTC := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim
  calc
    ∫ x in Ioi L, Real.exp (-b * x ^ 2)
        ≤ ∫ x in Ioi L, (1 / (2 * b * L)) *
            (2 * b * x * Real.exp (-b * x ^ 2)) := by
          refine setIntegral_mono_on (s := Ioi L) ?_ ?_ measurableSet_Ioi ?_
          · convert (integrable_exp_neg_mul_sq hb).integrableOn using 1
          · have hxint : Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) :=
              integrable_mul_exp_neg_mul_sq hb
            have hg : (fun x : ℝ => (1 / (2 * b * L)) *
                (2 * b * x * Real.exp (-b * x ^ 2))) =
                fun x : ℝ => (1 / (2 * b * L)) * (2 * b) *
                  (x * Real.exp (-b * x ^ 2)) := by
              funext x
              ring
            rw [hg]
            simpa [mul_assoc] using
              ((hxint.const_mul (2 * b)).const_mul (1 / (2 * b * L))).integrableOn
          · intro x hx
            have hx0 : 0 < x := lt_trans hL hx
            have h2 : 1 ≤ x / L := by
              rw [le_div_iff₀ hL]
              simpa using hx.le
            have h3 : Real.exp (-b * x ^ 2) ≤ (x / L) * Real.exp (-b * x ^ 2) :=
              le_mul_of_one_le_left (Real.exp_pos _).le h2
            calc Real.exp (-b * x ^ 2) ≤ (x / L) * Real.exp (-b * x ^ 2) := h3
              _ = (1 / (2 * b * L)) * (2 * b * x * Real.exp (-b * x ^ 2)) := by
                field_simp
    _ = (1 / (2 * b * L)) * ∫ x in Ioi L, (2 * b * x * Real.exp (-b * x ^ 2)) := by
          rw [integral_const_mul]
    _ = (1 / (2 * b * L)) * Real.exp (-b * L ^ 2) := by
          rw [hFTC]
          ring

/-- Integrability of `(1+x²)^k e^{-x²/4}` on the line, from the polynomial-growth Gaussian
integrability lemma of `DGExt.Analysis.Gaussian.Hermite`. -/
theorem sec07_integrable_one_add_sq_pow_mul_exp_neg_sq_div_four (k : ℕ) :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4)) := by
  have hbase : Integrable (fun x : ℝ =>
      (1 + |x|) ^ (2 * k) * Real.exp (-x ^ 2 / 4)) := by
    convert DifferentialGeometry.Analysis.Gaussian.integrable_one_add_abs_pow_mul_exp_neg_mul_sq
      (2 * k) (by norm_num : (0 : ℝ) < 1 / 4) using 1
    ext x
    ring_nf
  refine hbase.mono' ?_ ?_
  · fun_prop
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by
      nlinarith [abs_nonneg x, sq_abs x]
    calc (1 + x ^ 2) ^ k ≤ ((1 + |x|) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) h k
      _ = (1 + |x|) ^ (2 * k) := by rw [pow_mul]

/-- Polynomial Gaussian tail: for `L ≥ 4`,
`∫_{x>L} (1+x²)^k e^{-x²/4} dx ≤ C_k L^{2k+1} e^{-L²/4}`.  The proof splits at `2L`:
on `[L,2L]` the polynomial is bounded by `(1+4L²)^k`, and beyond `2L` the factor
`x^{2k}` is absorbed by `e^{x}` and then by `e^{-x²/8}`. -/
theorem sec07_integral_Ioi_one_add_sq_pow_mul_exp_neg_sq_div_four_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 4 ≤ L →
      ∫ x in Ioi L, (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4) ≤
        C * L ^ (2 * k + 1) * Real.exp (-L ^ 2 / 4) := by
  let f : ℝ → ℝ := fun x => (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4)
  have hInt : Integrable f := sec07_integrable_one_add_sq_pow_mul_exp_neg_sq_div_four k
  refine ⟨5 ^ k + 2 ^ (k + 1) * (2 * k).factorial, by positivity, ?_⟩
  intro L hL
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have h2L : L < 2 * L := by linarith
  have hdisj : Disjoint (Ioc L (2 * L)) (Ioi (2 * L)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy
  have hunion : Ioc L (2 * L) ∪ Ioi (2 * L) = Ioi L := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact hx.1
      · exact lt_trans h2L hx
    · intro hx
      by_cases h : x ≤ 2 * L
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hsplit : ∫ x in Ioi L, f x =
      (∫ x in Ioc L (2 * L), f x) + (∫ x in Ioi (2 * L), f x) := by
    have h := setIntegral_union (f := f) (μ := volume) hdisj measurableSet_Ioi
      hInt.integrableOn hInt.integrableOn
    rwa [hunion] at h
  have hmid : ∫ x in Ioc L (2 * L), f x ≤
      (1 + 4 * L ^ 2) ^ k * (L * Real.exp (-L ^ 2 / 4)) := by
    have hconst_int : IntegrableOn
        (fun _ : ℝ => (1 + 4 * L ^ 2) ^ k * Real.exp (-L ^ 2 / 4))
        (Ioc L (2 * L)) := by
      refine integrableOn_const ?_
      rw [Real.volume_Ioc]
      simp
    calc
      ∫ x in Ioc L (2 * L), f x
          ≤ ∫ x in Ioc L (2 * L),
              (1 + 4 * L ^ 2) ^ k * Real.exp (-L ^ 2 / 4) := by
            refine setIntegral_mono_on hInt.integrableOn hconst_int measurableSet_Ioc ?_
            intro x hx
            have hxL : L ≤ x := le_of_lt hx.1
            have hx2 : x ≤ 2 * L := hx.2
            have hpoly : (1 + x ^ 2) ^ k ≤ (1 + 4 * L ^ 2) ^ k := by
              apply pow_le_pow_left₀ (by positivity)
              nlinarith
            have hexp : Real.exp (-x ^ 2 / 4) ≤ Real.exp (-L ^ 2 / 4) := by
              apply Real.exp_le_exp.mpr
              nlinarith
            exact mul_le_mul hpoly hexp (by positivity) (by positivity)
      _ = (1 + 4 * L ^ 2) ^ k * (L * Real.exp (-L ^ 2 / 4)) := by
            rw [setIntegral_const]
            have h : 0 ≤ 2 * L - L := by linarith
            simp [Measure.real, Real.volume_Ioc, h]
            ring
  have htail : ∫ x in Ioi (2 * L), f x ≤
      (2 ^ k * (2 * k).factorial) * ((2 / L) * Real.exp (-L ^ 2 / 2)) := by
    have hexp_int : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 8 : ℝ) * x ^ 2))
        (Ioi (2 * L)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).integrableOn
    have hconst_int : IntegrableOn
        (fun x : ℝ => (2 ^ k * (2 * k).factorial) * Real.exp (-(1 / 8 : ℝ) * x ^ 2))
        (Ioi (2 * L)) := hexp_int.const_mul _
    calc
      ∫ x in Ioi (2 * L), f x
          ≤ ∫ x in Ioi (2 * L),
              (2 ^ k * (2 * k).factorial) * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
            refine setIntegral_mono_on hInt.integrableOn hconst_int measurableSet_Ioi ?_
            intro x hx
            have hx2L : 2 * L < x := hx
            have hx0 : 0 ≤ x := by linarith
            have hx8 : 8 ≤ x := by linarith
            have h1 : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith [sq_nonneg x]
            have h2 : (1 + x ^ 2) ^ k ≤ 2 ^ k * x ^ (2 * k) := by
              calc (1 + x ^ 2) ^ k ≤ (2 * x ^ 2) ^ k :=
                    pow_le_pow_left₀ (by positivity) h1 k
                _ = 2 ^ k * x ^ (2 * k) := by rw [mul_pow, ← pow_mul]
            have h3 : x ^ (2 * k) ≤ (2 * k).factorial * Real.exp x := by
              have h := Real.pow_div_factorial_le_exp x hx0 (2 * k)
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((2 * k).factorial : ℝ))] at h
              simpa [mul_comm] using h
            have h4 : Real.exp x * Real.exp (-x ^ 2 / 4) ≤
                Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hx8' : 0 ≤ x - 8 := by linarith
              have hmul : 0 ≤ x * (x - 8) := mul_nonneg hx0 hx8'
              nlinarith
            calc (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4)
                ≤ (2 ^ k * x ^ (2 * k)) * Real.exp (-x ^ 2 / 4) := by gcongr
              _ ≤ (2 ^ k * ((2 * k).factorial * Real.exp x)) * Real.exp (-x ^ 2 / 4) := by
                    gcongr
              _ = (2 ^ k * (2 * k).factorial) * (Real.exp x * Real.exp (-x ^ 2 / 4)) := by
                    ring
              _ ≤ (2 ^ k * (2 * k).factorial) * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
                    gcongr
      _ = (2 ^ k * (2 * k).factorial) *
            ∫ x in Ioi (2 * L), Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
            rw [integral_const_mul]
      _ ≤ (2 ^ k * (2 * k).factorial) *
            ((1 / (2 * (1 / 8 : ℝ) * (2 * L))) *
              Real.exp (-(1 / 8 : ℝ) * (2 * L) ^ 2)) := by
            gcongr
            exact sec07_integral_Ioi_exp_neg_mul_sq_le (1 / 8) (2 * L)
              (by norm_num) (by linarith)
      _ = (2 ^ k * (2 * k).factorial) * ((2 / L) * Real.exp (-L ^ 2 / 2)) := by
            have hcoef : 1 / (2 * (1 / 8 : ℝ) * (2 * L)) = 2 / L := by
              field_simp
              ring
            have harg : -(1 / 8 : ℝ) * (2 * L) ^ 2 = -L ^ 2 / 2 := by ring
            rw [hcoef, harg]
  have hmain : (∫ x in Ioc L (2 * L), f x) + (∫ x in Ioi (2 * L), f x) ≤
      (5 ^ k + 2 ^ (k + 1) * (2 * k).factorial) * L ^ (2 * k + 1) *
        Real.exp (-L ^ 2 / 4) := by
    refine (add_le_add hmid htail).trans ?_
    have hpoly : (1 + 4 * L ^ 2) ^ k * (L * Real.exp (-L ^ 2 / 4)) ≤
        5 ^ k * L ^ (2 * k + 1) * Real.exp (-L ^ 2 / 4) := by
      have h14 : 1 + 4 * L ^ 2 ≤ 5 * L ^ 2 := by nlinarith [sq_nonneg L]
      calc (1 + 4 * L ^ 2) ^ k * (L * Real.exp (-L ^ 2 / 4))
          ≤ (5 * L ^ 2) ^ k * (L * Real.exp (-L ^ 2 / 4)) := by gcongr
        _ = 5 ^ k * L ^ (2 * k) * (L * Real.exp (-L ^ 2 / 4)) := by
              rw [mul_pow, ← pow_mul]
        _ = 5 ^ k * L ^ (2 * k + 1) * Real.exp (-L ^ 2 / 4) := by ring
    have htail' : (2 ^ k * (2 * k).factorial) * ((2 / L) * Real.exp (-L ^ 2 / 2)) ≤
        2 ^ (k + 1) * (2 * k).factorial * L ^ (2 * k + 1) *
          Real.exp (-L ^ 2 / 4) := by
      have hLp : 1 ≤ L ^ (2 * k + 1) := one_le_pow₀ hL1
      have hexp : Real.exp (-L ^ 2 / 2) ≤ Real.exp (-L ^ 2 / 4) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg L]
      have h2L' : 2 / L ≤ 2 := by
        rw [div_le_iff₀ hLpos]
        nlinarith
      calc (2 ^ k * (2 * k).factorial) * ((2 / L) * Real.exp (-L ^ 2 / 2))
          ≤ (2 ^ k * (2 * k).factorial) * (2 * Real.exp (-L ^ 2 / 4)) := by gcongr
        _ ≤ 2 ^ (k + 1) * (2 * k).factorial * L ^ (2 * k + 1) *
              Real.exp (-L ^ 2 / 4) := by
              have hA : (0 : ℝ) ≤ (2 ^ k : ℝ) * ((2 * k).factorial : ℝ) * 2 := by
                positivity
              have hmul : ((2 ^ k : ℝ) * ((2 * k).factorial : ℝ) * 2) * 1 ≤
                  ((2 ^ k : ℝ) * ((2 * k).factorial : ℝ) * 2) * L ^ (2 * k + 1) :=
                mul_le_mul_of_nonneg_left hLp hA
              calc (2 ^ k * (2 * k).factorial) * (2 * Real.exp (-L ^ 2 / 4))
                  = ((2 ^ k : ℝ) * ((2 * k).factorial : ℝ) * 2) * 1 *
                      Real.exp (-L ^ 2 / 4) := by ring
                _ ≤ ((2 ^ k : ℝ) * ((2 * k).factorial : ℝ) * 2) * L ^ (2 * k + 1) *
                      Real.exp (-L ^ 2 / 4) :=
                    mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
                _ = 2 ^ (k + 1) * (2 * k).factorial * L ^ (2 * k + 1) *
                      Real.exp (-L ^ 2 / 4) := by ring
    calc (1 + 4 * L ^ 2) ^ k * (L * Real.exp (-L ^ 2 / 4)) +
          (2 ^ k * (2 * k).factorial) * ((2 / L) * Real.exp (-L ^ 2 / 2))
        ≤ 5 ^ k * L ^ (2 * k + 1) * Real.exp (-L ^ 2 / 4) +
            2 ^ (k + 1) * (2 * k).factorial * L ^ (2 * k + 1) *
              Real.exp (-L ^ 2 / 4) := add_le_add hpoly htail'
      _ = (5 ^ k + 2 ^ (k + 1) * (2 * k).factorial) * L ^ (2 * k + 1) *
            Real.exp (-L ^ 2 / 4) := by ring
  simp only [f] at hmain hsplit ⊢
  rw [hsplit]
  exact hmain

/-- The two-sided Gaussian tail: for `L ≥ 4`,
`∫_{|x| ≥ L} (1+x²)^k e^{-x²/4} dx ≤ C_k L^{2k+1} e^{-L²/4}`.  This is the
`|x|`-form used in the weighted defect estimate; it follows from the one-sided estimate by
evenness. -/
theorem sec07_integral_abs_ge_one_add_sq_pow_mul_exp_neg_sq_div_four_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 4 ≤ L →
      ∫ x in {x : ℝ | L ≤ |x|}, (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4) ≤
        C * L ^ (2 * k + 1) * Real.exp (-L ^ 2 / 4) := by
  obtain ⟨C, hC, hbound⟩ := sec07_integral_Ioi_one_add_sq_pow_mul_exp_neg_sq_div_four_le k
  refine ⟨2 * C, by positivity, ?_⟩
  intro L hL
  have hLpos : 0 < L := by linarith
  have hInt : Integrable (fun x : ℝ => (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4)) :=
    sec07_integrable_one_add_sq_pow_mul_exp_neg_sq_div_four k
  have hdisj : Disjoint (Iic (-L)) (Ici L) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_Iic, Set.mem_Ici] at hx hx'
    linarith
  have hunion : Iic (-L) ∪ Ici L = {x : ℝ | L ≤ |x|} := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · rw [Set.mem_Iic] at hx
        change L ≤ |x|
        have hx0 : x ≤ 0 := by linarith
        rw [abs_of_nonpos hx0]
        linarith
      · rw [Set.mem_Ici] at hx
        change L ≤ |x|
        have hx0 : 0 ≤ x := by linarith
        rw [abs_of_nonneg hx0]
        exact hx
    · intro hx
      have hxabs : L ≤ |x| := hx
      by_cases hx0 : x ≤ 0
      · exact Or.inl (by
          rw [Set.mem_Iic]
          rw [abs_of_nonpos hx0] at hxabs
          linarith)
      · exact Or.inr (by
          rw [Set.mem_Ici]
          rw [abs_of_nonneg (le_of_lt (not_le.mp hx0))] at hxabs
          linarith)
  have hsymm : (∫ x in Iic (-L), (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4)) =
      ∫ x in Ioi L, (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4) := by
    have h := integral_comp_neg_Ioi L
      (fun x : ℝ => (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4))
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [neg_sq]
  have hci : (∫ x in Ici L, (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4)) =
      ∫ x in Ioi L, (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4) := by
    rw [integral_Ici_eq_integral_Ioi]
  calc
    ∫ x in {x : ℝ | L ≤ |x|}, (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4)
        = ∫ x in Iic (-L) ∪ Ici L, (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4) := by
          rw [hunion]
    _ = (∫ x in Iic (-L), (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4)) +
          ∫ x in Ici L, (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4) := by
          rw [setIntegral_union hdisj measurableSet_Ici hInt.integrableOn hInt.integrableOn]
    _ = 2 * ∫ x in Ioi L, (1 + x ^ 2) ^ k * Real.exp (-x ^ 2 / 4) := by
          rw [hsymm, hci]
          ring
    _ ≤ 2 * (C * L ^ (2 * k + 1) * Real.exp (-L ^ 2 / 4)) := by
          gcongr
          exact hbound L hL
    _ = 2 * C * L ^ (2 * k + 1) * Real.exp (-L ^ 2 / 4) := by ring

/-- The weighted-`L²` core of `lem:extension-L2-defect`: for a probability measure, a
pointwise bound `|Φ| ≤ B` controls the weighted `L²` norm by `B`.  The geometric reduction from
the pulled-back defect to a pointwise bound is not formalized in this file. -/
theorem sec07_sqrt_integral_sq_le_of_pointwise
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {Φ : X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hΦ : Measurable Φ)
    (h : ∀ x, |Φ x| ≤ B) :
    Real.sqrt (∫ x, (Φ x) ^ 2 ∂μ) ≤ B := by
  have hInt : Integrable (fun x => (Φ x) ^ 2) μ := by
    refine Integrable.of_bound (hΦ.pow_const 2).aestronglyMeasurable (B ^ 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Φ x))]
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg (Φ x)) (h x) 2
  have hconst : Integrable (fun _ : X => B ^ 2) μ := integrable_const _
  have hle : (∫ x, (Φ x) ^ 2 ∂μ) ≤ ∫ _ : X, B ^ 2 ∂μ := by
    refine integral_mono hInt hconst ?_
    intro x
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg (Φ x)) (h x) 2
  rw [integral_const] at hle
  have hprob : μ.real univ = 1 := by simp
  have hle' : (∫ x, (Φ x) ^ 2 ∂μ) ≤ B ^ 2 := by
    simpa [hprob] using hle
  exact (Real.sqrt_le_left hB).mpr hle'

/-- The same weighted bound with the indicator of a material set `Ω`, the form in which the
statement layer writes the weighted defect on the collar. -/
theorem sec07_sqrt_integral_indicator_sq_le_of_pointwise
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {Φ : X → ℝ} {Ω : Set X} {B : ℝ} (hB : 0 ≤ B) (hΩ : MeasurableSet Ω)
    (hΦ : Measurable Φ) (h : ∀ x ∈ Ω, |Φ x| ≤ B) :
    Real.sqrt (∫ x, Ω.indicator (fun x => (Φ x) ^ 2) x ∂μ) ≤ B := by
  classical
  let Ψ : X → ℝ := fun x => if x ∈ Ω then Φ x else 0
  have hΨ : Measurable Ψ := Measurable.ite hΩ hΦ measurable_const
  have hpt : ∀ x, Ω.indicator (fun x => (Φ x) ^ 2) x = (Ψ x) ^ 2 := by
    intro x
    rw [Set.indicator_apply]
    by_cases hx : x ∈ Ω <;> simp [Ψ, hx]
  have hbound : ∀ x, |Ψ x| ≤ B := by
    intro x
    by_cases hx : x ∈ Ω
    · simpa [Ψ, hx] using h x hx
    · simpa [Ψ, hx] using hB
  simpa [hpt] using sec07_sqrt_integral_sq_le_of_pointwise μ hB hΨ hbound



/-! ## The entropy-dissipation calculation on a shorter window -/

/-- The abstract form of Perelman's integrated identity: the drop of `W` between two backward
times is the integral of the nonnegative dissipation density.  For the terminal kernel the
density is `(2/τ) I_z(τ)`; identifying it with the integral of `|Φ|²` is Perelman's identity
(`paper/generic-type-i.tex:2664--2672`); no instance for the terminal kernel is provided in this
file. -/
def Sec07DissipationIdentity (W I : ℝ → ℝ) : Prop :=
  ∀ s1 s2 : ℝ, 0 < s1 → s1 ≤ s2 → W s1 - W s2 = ∫ s in s1..s2, I s

/-- On the shorter window `[e^{-b}λ, e^{b}λ]` the entropy drop is the integral of the
dissipation density. -/
theorem sec07_entropyDrop_eq_integral_of_dissipation
    {W I : ℝ → ℝ} (hW : Sec07DissipationIdentity W I)
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) :
    W (Real.exp (-b) * lam) - W (Real.exp b * lam) =
      ∫ s in (Real.exp (-b) * lam)..(Real.exp b * lam), I s := by
  refine hW _ _ ?_ ?_
  · positivity
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hlam.le

/-- A pointwise lower bound for the dissipation on a time interval gives a lower bound for the
entropy drop.  This is the monotonicity step of the shorter-window theorem. -/
theorem sec07_entropyDrop_ge_window_of_dissipation
    {W I : ℝ → ℝ} (hW : Sec07DissipationIdentity W I)
    {a b c : ℝ} (hab : 0 < a) (hle : a ≤ b)
    (hIint : IntervalIntegrable I volume a b)
    (hI : ∀ s ∈ Icc a b, c ≤ I s) :
    c * (b - a) ≤ W a - W b := by
  rw [hW a b hab hle]
  have hmono : (∫ s in a..b, c) ≤ ∫ s in a..b, I s := by
    refine intervalIntegral.integral_mono_on hle ?_ hIint ?_
    · exact intervalIntegrable_const
    · exact hI
  have hconst : (∫ s in a..b, c) = c * (b - a) := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  rwa [hconst] at hmono

/-! ## From a one-sided dissipation bound to the logarithmic radius estimate -/

/-- If `A i → ∞`, then eventually `A i²` dominates any fixed constant. -/
theorem sec07_eventually_sq_ge_const_of_tendsto_atTop {A : ℕ → ℝ}
    (hA : Tendsto A atTop atTop) (K : ℝ) :
    ∀ᶠ i in atTop, K ≤ (A i) ^ 2 := by
  have h0 : 0 ≤ Real.sqrt (max 0 K) := Real.sqrt_nonneg _
  filter_upwards [hA.eventually (eventually_ge_atTop (Real.sqrt (max 0 K)))] with i hi
  have hA0 : 0 ≤ A i := le_trans h0 hi
  have hsq : (Real.sqrt (max 0 K)) ^ 2 ≤ (A i) ^ 2 :=
    pow_le_pow_left₀ h0 hi 2
  rw [Real.sq_sqrt (le_max_left 0 K)] at hsq
  exact le_trans (le_max_right 0 K) hsq

/-- `√(max 0 x) = √x`: `Real.sqrt` is already zero on the negative half-line. -/
theorem sec07_sqrt_max_zero_eq_sqrt (x : ℝ) :
    Real.sqrt (max 0 x) = Real.sqrt x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_right hx]
  · rw [max_eq_left hx.le, Real.sqrt_eq_zero_of_nonpos hx.le, Real.sqrt_zero]

/-- For every `0 < ε < 1` there is `η > 0` with `(1-ε)²(1+η) < 1`. -/
theorem sec07_exists_eta_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ η : ℝ, 0 < η ∧ (1 - ε) ^ 2 * (1 + η) < 1 := by
  have h1ε : 0 < 1 - ε := by linarith
  have hsq_lt : (1 - ε) ^ 2 < 1 := by nlinarith
  let η : ℝ := (1 - (1 - ε) ^ 2) / (2 * (1 - ε) ^ 2)
  have hden : 0 < 2 * (1 - ε) ^ 2 := by positivity
  have hnum : 0 < 1 - (1 - ε) ^ 2 := by linarith
  have hηpos : 0 < η := by
    dsimp [η]
    exact div_pos hnum hden
  refine ⟨η, hηpos, ?_⟩
  have hcalc : (1 - ε) ^ 2 * (1 + η) = (1 + (1 - ε) ^ 2) / 2 := by
    dsimp [η]
    field_simp
    ring
  rw [hcalc]
  linarith

/-- The real-analysis core of `thm:proper-entropy-radius` and of the shorter-window theorem:
if the dissipation `d i` is at least `c exp(-(1+η) A i²/4)` and `A i → ∞`, then for every
`0 < ε < 1` with `(1-ε)²(1+η) < 1` one eventually has
`(1-ε) 2√(log(1/d i)) ≤ A i`. -/
theorem sec07_entropy_radius_lower_bound {d A : ℕ → ℝ} {c η ε : ℝ}
    (hc : 0 < c) (hε1 : ε < 1) (hηε : (1 - ε) ^ 2 * (1 + η) < 1)
    (hd : ∀ᶠ i in atTop, 0 < d i)
    (hlow : ∀ᶠ i in atTop, c * Real.exp (-(1 + η) * (A i) ^ 2 / 4) ≤ d i)
    (hA : Tendsto A atTop atTop) :
    ∀ᶠ i in atTop, (1 - ε) * (2 * Real.sqrt (Real.log (1 / d i))) ≤ A i := by
  let κ : ℝ := 1 - (1 - ε) ^ 2 * (1 + η)
  have hκ : 0 < κ := by
    dsimp [κ]
    linarith
  let K : ℝ := ((1 - ε) ^ 2 * 4 * Real.log (1 / c)) / κ
  have hKs : ∀ᶠ i in atTop, K ≤ (A i) ^ 2 :=
    sec07_eventually_sq_ge_const_of_tendsto_atTop hA K
  filter_upwards [hd, hlow, hKs, hA.eventually (eventually_ge_atTop 0)] with i hd hlow hK hA0
  by_cases hd1 : d i < 1
  · have hdpos : 0 < d i := hd
    have h1d : 1 < 1 / d i := by
      rw [one_lt_div hdpos]
      linarith
    have hlog_nonneg : 0 ≤ Real.log (1 / d i) := Real.log_nonneg (le_of_lt h1d)
    have hlog_low : Real.log (1 / d i) ≤ -Real.log c + (1 + η) * (A i) ^ 2 / 4 := by
      have hlow' := Real.log_le_log
        (by positivity : 0 < c * Real.exp (-(1 + η) * (A i) ^ 2 / 4)) hlow
      have hlogc : Real.log (c * Real.exp (-(1 + η) * (A i) ^ 2 / 4)) =
          Real.log c + (-(1 + η) * (A i) ^ 2 / 4) := by
        rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [hlogc] at hlow'
      have hinv : Real.log (1 / d i) = -Real.log (d i) := by
        rw [one_div, Real.log_inv]
      rw [hinv]
      linarith
    have hlogc' : Real.log (1 / c) = -Real.log c := by
      rw [one_div, Real.log_inv]
    have hkey : (1 - ε) ^ 2 * 4 * Real.log (1 / d i) ≤ (A i) ^ 2 := by
      have hmul : (1 - ε) ^ 2 * 4 * Real.log (1 / d i) ≤
          (1 - ε) ^ 2 * 4 * (-Real.log c + (1 + η) * (A i) ^ 2 / 4) := by
        have hcoef : 0 ≤ (1 - ε) ^ 2 * 4 := by positivity
        exact mul_le_mul_of_nonneg_left hlog_low hcoef
      have hK' : ((1 - ε) ^ 2 * 4 * Real.log (1 / c)) / κ ≤ (A i) ^ 2 := by
        simpa [K] using hK
      have hsplit : (1 - ε) ^ 2 * 4 * (-Real.log c + (1 + η) * (A i) ^ 2 / 4) =
          (1 - ε) ^ 2 * 4 * Real.log (1 / c) + (1 - κ) * (A i) ^ 2 := by
        rw [hlogc']
        dsimp [κ]
        ring
      rw [hsplit] at hmul
      have hκA : κ * (A i) ^ 2 ≥ (1 - ε) ^ 2 * 4 * Real.log (1 / c) := by
        have hK'' : (1 - ε) ^ 2 * 4 * Real.log (1 / c) ≤ (A i) ^ 2 * κ := by
          rw [div_le_iff₀ hκ] at hK'
          exact hK'
        nlinarith
      linarith
    have hleft_nonneg : 0 ≤ (1 - ε) * (2 * Real.sqrt (Real.log (1 / d i))) := by
      have h1ε : 0 < 1 - ε := by linarith
      positivity
    have hsq : ((1 - ε) * (2 * Real.sqrt (Real.log (1 / d i)))) ^ 2 ≤ (A i) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nonneg]
      nlinarith [hkey]
    exact (sq_le_sq₀ hleft_nonneg hA0).mp hsq
  · have hdge : 1 ≤ d i := le_of_not_gt hd1
    have h1d_le : 1 / d i ≤ 1 := by
      rw [div_le_one hd]
      exact hdge
    have hlog_nonpos : Real.log (1 / d i) ≤ 0 :=
      Real.log_nonpos (le_of_lt (one_div_pos.mpr hd)) h1d_le
    have hsqrt : Real.sqrt (Real.log (1 / d i)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos hlog_nonpos
    rw [hsqrt]
    simp only [mul_zero]
    exact hA0


/-! ## The geometric vocabulary and the isolated inputs -/

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [ConnectedSpace M]

local instance sec07ERInst1 : MeasurableSpace M := borel M
local instance sec07ERInst2 : BorelSpace M := ⟨rfl⟩

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

/-- The set of admissible radii of the statement layer, with the nonnegativity convention of
`chartRadius`.  The paper defines `A_i` as the supremum of these radii and proves it is finite
by a volume bound; the statement layer's `sSup` representation needs that boundedness as a
separate hypothesis (see `chartRadius_eq_zero_of_not_bddAbove`). -/
noncomputable def Sec07AdmissibleRadii (G : CylDeckGroup.{u}) (z : TerminalKernel S K)
    (lam : ℝ) (j : ℕ) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧
    Nonempty (Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) lam)
      (rescaledSlicePotential (S := S) (K := K) z lam) j s)}

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- `chartRadius` is the supremum of `Sec07AdmissibleRadii`. -/
theorem chartRadius_eq_sSup_admissible (G : CylDeckGroup.{u}) (z : TerminalKernel S K)
    (lam : ℝ) (j : ℕ) :
    chartRadius (S := S) (K := K) (T := T) G z lam j =
      sSup (Sec07AdmissibleRadii (S := S) (K := K) (T := T) G z lam j) := rfl

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The chart radius is nonnegative, even for an empty or unbounded admissible set. -/
theorem chartRadius_nonneg (G : CylDeckGroup.{u}) (z : TerminalKernel S K)
    (lam : ℝ) (j : ℕ) :
    0 ≤ chartRadius (S := S) (K := K) (T := T) G z lam j := by
  rw [chartRadius_eq_sSup_admissible]
  exact Real.sSup_nonneg (fun s hs => hs.1)

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- If the admissible set is unbounded above, `Real.sSup` returns `0`, not the intended
`+∞`.  This is the reason the paper's volume bound on `A_i` must be supplied before
`chartRadius` can be used as a supremum in the usual order-theoretic sense. -/
theorem chartRadius_eq_zero_of_not_bddAbove (G : CylDeckGroup.{u}) (z : TerminalKernel S K)
    (lam : ℝ) (j : ℕ)
    (h : ¬ BddAbove (Sec07AdmissibleRadii (S := S) (K := K) (T := T) G z lam j)) :
    chartRadius (S := S) (K := K) (T := T) G z lam j = 0 := by
  rw [chartRadius_eq_sSup_admissible]
  exact Real.sSup_of_not_bddAbove h

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The faithful bounded-supremum API: an admissible radius is at most `chartRadius` once the
volume bound (boundedness of the admissible set) is known. -/
theorem le_chartRadius_of_mem (G : CylDeckGroup.{u}) (z : TerminalKernel S K)
    (lam : ℝ) (j : ℕ)
    (hBdd : BddAbove (Sec07AdmissibleRadii (S := S) (K := K) (T := T) G z lam j))
    {s : ℝ} (hs : s ∈ Sec07AdmissibleRadii (S := S) (K := K) (T := T) G z lam j) :
    s ≤ chartRadius (S := S) (K := K) (T := T) G z lam j := by
  rw [chartRadius_eq_sSup_admissible]
  exact le_csSup hBdd hs

/-- `entropyDropE` at `δ = 0` is `0` in Lean because `1/0 = 0` and `log 0 = 0`; the paper
sets `E_i = +∞` in that case.  The statements always assume `0 < δ_i`, so the two conventions
agree on their domain. -/
theorem entropyDropE_zero : entropyDropE 0 = 0 := by
  simp [entropyDropE]

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Smoothness of the terminal potential from a smooth positive terminal density.  This
discharges the `hfs` input of the geometric wrappers from `HasSmoothDensity`. -/
theorem terminalKernelPotential_contMDiff (z : TerminalKernel S K) {s : ℝ} (hs : s < T)
    (h : HasSmoothDensityAt (S := S) (K := K) z s) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalKernelPotential (S := S) (K := K) z s) := by
  intro y
  let p : ℝ := DifferentialGeometry.RicciFlow.Entropy.perelmanDensityPrefactor 3 (T - s)
  have hpref : 0 < p := by
    dsimp [p]
    exact DifferentialGeometry.RicciFlow.Entropy.prefactor_pos 3 (by linarith)
  have hρ := terminalKernelDensity_contMDiff (S := S) (K := K) z h
  have hpos := terminalKernelDensity_pos (S := S) (K := K) z h y
  have hq : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y => terminalKernelDensity (S := S) (K := K) z s y / p) y :=
    (hρ y).div_const p
  have hne : terminalKernelDensity (S := S) (K := K) z s y / p ≠ 0 :=
    div_ne_zero hpos.ne' hpref.ne'
  have hlog : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y => Real.log (terminalKernelDensity (S := S) (K := K) z s y / p)) y :=
    (Real.contDiffAt_log.2 hne).comp_contMDiffAt
      (f := fun y => terminalKernelDensity (S := S) (K := K) z s y / p) (x := y) hq
  unfold terminalKernelPotential DifferentialGeometry.RicciFlow.Entropy.perelmanPotential
  exact hlog.neg

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Smoothness of the rescaled slice potential on a positive scale below `T`, from a smooth
terminal density. -/
theorem rescaledSlicePotential_contMDiff (z : TerminalKernel S K) {lam : ℝ}
    (h0 : 0 < lam) (hT : lam < T) (hdens : HasSmoothDensity (S := S) (K := K) z) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (rescaledSlicePotential (S := S) (K := K) z lam) := by
  unfold rescaledSlicePotential
  exact terminalKernelPotential_contMDiff z (by linarith)
    (hdens (T - lam) ⟨by linarith, by linarith⟩)

/-- Perelman's integrated identity for the terminal kernel, with integrand
`(2/τ)·solitonDefect z (log(1/τ))`.  This is an explicit `Prop`; it is not proved in this file.
It is used only by the conditional bridge theorems below, not by the final radius conclusions. -/
def Sec07PerelmanIdentity (z : TerminalKernel S K) : Prop :=
  ∀ s1 s2 : ℝ, 0 < s1 → s1 ≤ s2 → s2 ≤ T →
    terminalWEntropy (S := S) (K := K) z s1 -
        terminalWEntropy (S := S) (K := K) z s2 =
      ∫ τ in s1..s2, (2 / τ) * solitonDefect (S := S) (K := K) z (Real.log (1 / τ))

/-- Conditional bridge: the shorter-window drop of `terminalWEntropy` is the integral of the
dissipation density, assuming Perelman's identity. -/
theorem sec07_shorterWindow_drop_eq_integral_of_perelman
    {z : TerminalKernel S K} (hId : Sec07PerelmanIdentity (S := S) (K := K) z)
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam)
    (hT : Real.exp b * lam ≤ T) :
    terminalWEntropy (S := S) (K := K) z (Real.exp (-b) * lam) -
        terminalWEntropy (S := S) (K := K) z (Real.exp b * lam) =
      ∫ τ in (Real.exp (-b) * lam)..(Real.exp b * lam),
        (2 / τ) * solitonDefect (S := S) (K := K) z (Real.log (1 / τ)) := by
  exact hId _ _ (by positivity)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hlam.le) hT

/-- Conditional bridge: a pointwise lower bound on the dissipation density, together with
Perelman's identity, gives a lower bound on the actual terminal-entropy drop.  The hypothesis is
on `(2/τ)·solitonDefect`, not on `chartRadius` and not on the final radius inequality. -/
theorem sec07_entropyDrop_ge_window_of_perelman
    {z : TerminalKernel S K} (hId : Sec07PerelmanIdentity (S := S) (K := K) z)
    {a b c : ℝ} (ha : 0 < a) (hle : a ≤ b) (hb : b ≤ T)
    (hint : IntervalIntegrable
      (fun τ : ℝ => (2 / τ) * solitonDefect (S := S) (K := K) z (Real.log (1 / τ)))
      volume a b)
    (hI : ∀ τ ∈ Icc a b,
      c ≤ (2 / τ) * solitonDefect (S := S) (K := K) z (Real.log (1 / τ))) :
    c * (b - a) ≤ terminalWEntropy (S := S) (K := K) z a -
      terminalWEntropy (S := S) (K := K) z b := by
  rw [hId a b ha hle hb]
  have hmono : (∫ τ in a..b, c) ≤
      ∫ τ in a..b, (2 / τ) * solitonDefect (S := S) (K := K) z (Real.log (1 / τ)) := by
    refine intervalIntegral.integral_mono_on hle ?_ hint ?_
    · exact intervalIntegrable_const
    · exact hI
  have hconst : (∫ τ in a..b, c) = c * (b - a) := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  rwa [hconst] at hmono

/-- Conditional theorem with the exact conclusion of
`Sec07EntropyDropShorterWindowStatement`.  This is only a reduction: its pointwise dissipation
hypothesis `hDiss` contains `chartRadius` and, after integration, is the substantive one-sided
radius lower bound that the packet asks to prove.  It is not an independent
collar/Shi/Łojasiewicz input.  The theorem also assumes Perelman's identity, interval
integrability, and the per-sequence `chartRadius → ∞` input. -/
theorem sec07EntropyDropShorterWindowStatement_of_perelman_pointwise
    (hId : ∀ z : TerminalKernel S K, Sec07PerelmanIdentity (S := S) (K := K) z)
    (hDiss : ∀ (η : ℝ), 0 < η →
      ∀ (b : ℝ) (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ) (j : ℕ),
        0 < b → b ≤ Real.log 2 → 5 ≤ j →
        IsClosedRicciFlowHeatKernel (S := S) (K := K) →
        HasSmoothDensity (S := S) (K := K) z →
        (∀ i, 0 < lam i ∧ lam i < T) →
        Tendsto lam atTop (𝓝 0) →
        HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
          ∀ τ ∈ Icc (Real.exp (-b) * lam i) (Real.exp b * lam i),
            c * Real.exp (-(1 + η) *
              (chartRadius (S := S) (K := K) (T := T) G z (lam i) j) ^ 2 / 4) /
                ((Real.exp b - Real.exp (-b)) * lam i) ≤
              (2 / τ) * solitonDefect (S := S) (K := K) z (Real.log (1 / τ)))
    (hInt : ∀ (b : ℝ) (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ)
      (j i : ℕ),
      0 < b → b ≤ Real.log 2 → 5 ≤ j →
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      (∀ i, 0 < lam i ∧ lam i < T) →
      Tendsto lam atTop (𝓝 0) →
      HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
      IntervalIntegrable
        (fun τ : ℝ => (2 / τ) * solitonDefect (S := S) (K := K) z (Real.log (1 / τ)))
        volume (Real.exp (-b) * lam i) (Real.exp b * lam i))
    (hA : ∀ (j : ℕ) (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ),
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      (∀ i, 0 < lam i ∧ lam i < T) →
      Tendsto lam atTop (𝓝 0) →
      HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
      Tendsto (fun i =>
        chartRadius (S := S) (K := K) (T := T) G z (lam i) j) atTop atTop) :
    Sec07EntropyDropShorterWindowStatement (S := S) (K := K) := by
  intro ε b j hε0 hε1 hb0 hb1 hj z G lam hker hdens hlam hlam0 htan
  obtain ⟨η, hηpos, hηε⟩ := sec07_exists_eta_small hε0 hε1
  obtain ⟨c, hc, hdiss⟩ := hDiss η hηpos b z G lam j hb0 hb1 hj
    hker hdens hlam hlam0 htan
  have hpi := hdiss
  let A : ℕ → ℝ := fun i =>
    chartRadius (S := S) (K := K) (T := T) G z (lam i) j
  let d : ℕ → ℝ := fun i =>
    terminalWEntropy (S := S) (K := K) z (Real.exp (-b) * lam i) -
      terminalWEntropy (S := S) (K := K) z (Real.exp b * lam i)
  have hT : ∀ᶠ i in atTop, Real.exp b * lam i ≤ T := by
    have hlim : Tendsto (fun i => Real.exp b * lam i) atTop (𝓝 0) := by
      simpa using hlam0.const_mul (Real.exp b)
    filter_upwards [hlim.eventually (isOpen_Iio.mem_nhds hT)] with i hi
    exact le_of_lt hi
  have hlow : ∀ᶠ i in atTop, c * Real.exp (-(1 + η) * (A i) ^ 2 / 4) ≤ d i := by
    filter_upwards [hT, hpi] with i hTi hpi
    have ha : 0 < Real.exp (-b) * lam i :=
      mul_pos (Real.exp_pos _) (hlam i).1
    have hlen : 0 < Real.exp b * lam i - Real.exp (-b) * lam i := by
      have hsub : Real.exp (-b) < Real.exp b :=
        Real.exp_lt_exp.mpr (by linarith)
      have h := mul_pos (sub_pos.mpr hsub) (hlam i).1
      nlinarith
    have hlen' : 0 < (Real.exp b - Real.exp (-b)) * lam i := by nlinarith
    have hIdi := hId z (Real.exp (-b) * lam i) (Real.exp b * lam i) ha (by linarith) hTi
    have hcoef : 0 ≤ c * Real.exp (-(1 + η) * (A i) ^ 2 / 4) /
        ((Real.exp b - Real.exp (-b)) * lam i) := by
      apply div_nonneg
      · exact mul_nonneg hc.le (Real.exp_pos _).le
      · exact le_of_lt hlen'
    have hmono : (∫ τ in (Real.exp (-b) * lam i)..(Real.exp b * lam i),
        c * Real.exp (-(1 + η) * (A i) ^ 2 / 4) /
          ((Real.exp b - Real.exp (-b)) * lam i)) ≤
        ∫ τ in (Real.exp (-b) * lam i)..(Real.exp b * lam i),
          (2 / τ) * solitonDefect (S := S) (K := K) z (Real.log (1 / τ)) := by
      refine intervalIntegral.integral_mono_on (by nlinarith [hlen'] : Real.exp (-b) * lam i ≤
        Real.exp b * lam i) ?_ ?_ ?_
      · exact intervalIntegrable_const
      · exact hInt b z G lam j i hb0 hb1 hj hker hdens hlam hlam0 htan
      · intro τ hτ
        exact hpi τ hτ
    have hconst : (∫ τ in (Real.exp (-b) * lam i)..(Real.exp b * lam i),
        c * Real.exp (-(1 + η) * (A i) ^ 2 / 4) /
          ((Real.exp b - Real.exp (-b)) * lam i)) =
        c * Real.exp (-(1 + η) * (A i) ^ 2 / 4) := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      have hne : Real.exp b - Real.exp (-b) ≠ 0 := by
        have hsub : 0 < Real.exp b - Real.exp (-b) := by
          by_contra h
          have hle : Real.exp b - Real.exp (-b) ≤ 0 := le_of_not_gt h
          nlinarith [hlen, (hlam i).1]
        exact hsub.ne'
      have hlamne : lam i ≠ 0 := (hlam i).1.ne'
      field_simp [hne, hlamne]
    rw [← hIdi] at hmono
    rw [hconst] at hmono
    exact hmono
  have hdpos : ∀ᶠ i in atTop, 0 < d i := by
    filter_upwards [hlow] with i hi
    exact lt_of_lt_of_le (by positivity) hi
  have hmain : ∀ᶠ i in atTop,
      (1 - ε) * (2 * Real.sqrt (Real.log (1 / d i))) ≤ A i :=
    sec07_entropy_radius_lower_bound hc hε1 hηε hdpos hlow
      (hA j z G lam hker hdens hlam hlam0 htan)
  have hboth : ∀ᶠ i in atTop,
      0 < d i ∧ (1 - ε) * (2 * Real.sqrt (Real.log (1 / d i))) ≤ A i :=
    hdpos.and hmain
  obtain ⟨i0, hi0⟩ := eventually_atTop.1 hboth
  exact ⟨i0, fun i hi => by simpa [d, A] using hi0 i hi⟩

/-- `thm:proper-entropy-radius` is the `b = log 2` case of the shorter-window theorem:
at `b = log 2`, `e^{-b}λ = λ/2` and `e^{b}λ = 2λ`, so the shorter-window drop is
`sec07EntropyDrop`. -/
theorem thmProperEntropyRadius_of_shorterWindow
    (hShort : Sec07EntropyDropShorterWindowStatement (S := S) (K := K)) :
    ThmProperEntropyRadiusStatement (S := S) (K := K) := by
  intro ε j hε0 hε1 hj z G lam hker hdens hlam hlam0 htan
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨i0, hi0⟩ := hShort ε (Real.log 2) j hε0 hε1 hlog2pos le_rfl hj
    z G lam hker hdens hlam hlam0 htan
  refine ⟨i0, fun i hi => ?_⟩
  have h := hi0 i hi
  have hexp_neg : Real.exp (-(Real.log 2)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hexp_pos : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hd : Real.exp (-(Real.log 2)) * lam i = lam i / 2 := by
    rw [hexp_neg]
    ring
  have hd2 : Real.exp (Real.log 2) * lam i = 2 * lam i := by
    rw [hexp_pos]
  dsimp only at h
  rw [hd, hd2] at h
  simpa [sec07EntropyDrop, entropyDropE] using h

/-- The one-sided dissipation lower bound isolated from the material trace estimate.  It says
that a dissipation integral `d_i` is at least `c exp(-(1+η) A_i²/4)` for every `η > 0`, where
`A_i` is the chart radius.  This is the one-sided lower bound that the wrappers ultimately
assume, directly or via the circular trace input; it is an explicit extra assumption, not a
proved conclusion.  The paper's almost-maximal-chart argument (`paper/generic-type-i.tex:3320--3393`
and `:3640--3672`) is not formalized here. -/
def Sec07DissipationLowerBound (d A : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
    c * Real.exp (-(1 + η) * (A i) ^ 2 / 4) ≤ d i

/-- Conditional exact `prop:instant-radius`: from the one-sided lower bound on the single-slice
defect `I_i = solitonDefect z (log(1/λ_i))` and the per-sequence `chartRadius → ∞` input, prove
the exact `PropInstantRadiusStatement`.  This is only a reduction: the lower-bound hypothesis is
the target-strength instant-defect estimate (it contains `chartRadius`), not an independent
geometric input. -/
theorem propInstantRadiusStatement_of_dissipationLowerBound
    (hLow : ∀ (j : ℕ) (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ),
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      (∀ i, 0 < lam i ∧ lam i < T) →
      Tendsto lam atTop (𝓝 0) →
      HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
      Sec07DissipationLowerBound
        (fun i => solitonDefect (S := S) (K := K) z (Real.log (1 / lam i)))
        (fun i => chartRadius (S := S) (K := K) (T := T) G z (lam i) j))
    (hA : ∀ (j : ℕ) (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ),
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      (∀ i, 0 < lam i ∧ lam i < T) →
      Tendsto lam atTop (𝓝 0) →
      HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
      Tendsto (fun i =>
        chartRadius (S := S) (K := K) (T := T) G z (lam i) j) atTop atTop) :
    PropInstantRadiusStatement (S := S) (K := K) := by
  intro ε j hε0 hj z G lam hker hdens hlam hlam0 htan
  have hA' := hA j z G lam hker hdens hlam hlam0 htan
  have hLow' := hLow j z G lam hker hdens hlam hlam0 htan
  let I : ℕ → ℝ := fun i => solitonDefect (S := S) (K := K) z (Real.log (1 / lam i))
  let A : ℕ → ℝ := fun i =>
    chartRadius (S := S) (K := K) (T := T) G z (lam i) j
  by_cases hε1 : ε < 1
  · obtain ⟨η, hηpos, hηε⟩ := sec07_exists_eta_small hε0 hε1
    obtain ⟨c, hc, hlow⟩ := hLow' η hηpos
    have hd : ∀ᶠ i in atTop, 0 < I i := by
      filter_upwards [hlow] with i hi
      exact lt_of_lt_of_le (by positivity) hi
    have hmain : ∀ᶠ i in atTop,
        (1 - ε) * (2 * Real.sqrt (Real.log (1 / I i))) ≤ A i :=
      sec07_entropy_radius_lower_bound hc hε1 hηε hd hlow hA'
    have hboth : ∀ᶠ i in atTop,
        0 < I i ∧ (1 - ε) * (2 * Real.sqrt (Real.log (1 / I i))) ≤ A i :=
      hd.and hmain
    obtain ⟨i0, hi0⟩ := eventually_atTop.1 hboth
    refine ⟨i0, fun i hi => ?_⟩
    have hpos := (hi0 i hi).1
    have hineq := (hi0 i hi).2
    have hsqrt : Real.sqrt (max 0 (Real.log (1 / I i))) =
        Real.sqrt (Real.log (1 / I i)) := sec07_sqrt_max_zero_eq_sqrt _
    refine ⟨by simpa [I] using hpos, ?_⟩
    rw [hsqrt]
    simpa [I, A] using hineq
  · have hεge : 1 ≤ ε := le_of_not_gt hε1
    obtain ⟨η, hηpos⟩ : ∃ η : ℝ, 0 < η := ⟨1, by norm_num⟩
    obtain ⟨c, hc, hlow⟩ := hLow' η hηpos
    have hd : ∀ᶠ i in atTop, 0 < I i := by
      filter_upwards [hlow] with i hi
      exact lt_of_lt_of_le (by positivity) hi
    obtain ⟨i0, hi0⟩ := eventually_atTop.1 hd
    refine ⟨i0, fun i hi => ?_⟩
    have hpos : 0 < I i := hi0 i hi
    have hA0 : 0 ≤ A i := chartRadius_nonneg (S := S) (K := K) (T := T) G z (lam i) j
    have hcoef : 1 - ε ≤ 0 := by linarith
    have hEI : 0 ≤ 2 * Real.sqrt (max 0 (Real.log (1 / I i))) := by positivity
    have hle : (1 - ε) * (2 * Real.sqrt (max 0 (Real.log (1 / I i)))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoef hEI
    exact ⟨by simpa [I] using hpos, le_trans hle hA0⟩

/-- Faithful fixed form of `LemExtensionL2DefectStatement`: the incoming chart `Fin` is removed,
the pointwise defect bound is imposed on the whole axial domain `|x| ≤ L+D` (not only the inner
region and a collar), and the conclusion is the weighted `L²` bound on that same domain.  This is
a precise target for the missing cutoff-extension estimate; it is not proved here. -/
def LemExtensionL2DefectStatementFixed : Prop :=
  ∀ (σ D a d c : ℝ) (j : ℕ),
    0 < σ → σ < 1 / 10 → 0 < D → 0 < a → 0 < d → 5 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ) (L : ℕ → ℝ),
    c = G.c →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    (hfs : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i))) →
    Tendsto L atTop atTop →
    (∀ i, L i ≤ (1 - 2 * σ) *
      entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))) →
    (F : ∀ i, ApproxCylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i) D a d) →
    (∀ i : ℕ, ∀ p : (F i).U, |((p : Sec07CylModel).2)| ≤ L i + D →
      defectJetNorm (I := I) (M := M)
        (rescaledSliceMetric (S := S) (T := T) (lam i))
        (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) 0
        ((F i).F p) ≤
          Real.exp (-(1 + 2 * σ) * (L i) ^ 2 / 8)) →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      weightedChartDefectL2 (I := I) (N := M) (H := H) (F i).F
        (rescaledSliceMetric (S := S) (T := T) (lam i))
        (rescaledSlicePotential (S := S) (K := K) z (lam i))
        (axialClosed (L i + D)) 0 ≤
          Real.exp (-(1 + 2 * σ) * (L i) ^ 2 / 8)

/-- The extended-real chart radius: the supremum of `Sec07AdmissibleRadii` in `ℝ≥0∞`.  This is
the faithful replacement for `chartRadius` when the admissible set is unbounded; it returns
`⊤` rather than `0`. -/
noncomputable def chartRadiusFixed (G : CylDeckGroup.{u}) (z : TerminalKernel S K)
    (lam : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨆ (s : {s : ℝ // s ∈ Sec07AdmissibleRadii (S := S) (K := K) (T := T) G z lam j}),
    ENNReal.ofReal (s : ℝ)

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- If the admissible set is unbounded above, the extended-real radius is `⊤` (the paper's
intended value), not `0`. -/
theorem chartRadiusFixed_eq_top_of_not_bddAbove (G : CylDeckGroup.{u})
    (z : TerminalKernel S K) (lam : ℝ) (j : ℕ)
    (h : ¬ BddAbove (Sec07AdmissibleRadii (S := S) (K := K) (T := T) G z lam j)) :
    chartRadiusFixed (S := S) (K := K) (T := T) G z lam j = ⊤ := by
  rw [chartRadiusFixed, iSup_eq_top]
  intro b hb
  have hb_ne_top : b ≠ ⊤ := ne_of_lt hb
  have hb_eq : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hb_ne_top
  obtain ⟨s, hs, hsr⟩ := not_bddAbove_iff.mp h (b.toReal + 1)
  have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  refine ⟨⟨s, hs⟩, ?_⟩
  rw [← hb_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- On a bounded admissible set, the extended-real radius is the `ofReal` of the real
`chartRadius`.  This bridges the fixed audit definition to the statement layer. -/
theorem chartRadiusFixed_eq_ofReal_of_bddAbove (G : CylDeckGroup.{u})
    (z : TerminalKernel S K) (lam : ℝ) (j : ℕ)
    (hBdd : BddAbove (Sec07AdmissibleRadii (S := S) (K := K) (T := T) G z lam j)) :
    chartRadiusFixed (S := S) (K := K) (T := T) G z lam j =
      ENNReal.ofReal (chartRadius (S := S) (K := K) (T := T) G z lam j) := by
  rw [chartRadius_eq_sSup_admissible]
  refine le_antisymm ?_ ?_
  · rw [chartRadiusFixed]
    refine iSup_le ?_
    intro s
    exact ENNReal.ofReal_le_ofReal (le_csSup hBdd s.2)
  · rw [chartRadiusFixed]
    refine (le_iSup_iff_forall_lt).mpr ?_
    intro b hb
    by_cases hb_top : b = ⊤
    · rw [hb_top] at hb
      exact (not_lt_of_ge le_top hb).elim
    · have hb_eq : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hb_top
      have hsSup_nonneg : 0 ≤ sSup (Sec07AdmissibleRadii (S := S) (K := K) (T := T) G z lam j) :=
        Real.sSup_nonneg (fun s hs => hs.1)
      have hsSup_pos : 0 < sSup (Sec07AdmissibleRadii (S := S) (K := K) (T := T) G z lam j) := by
        rcases lt_or_eq_of_le hsSup_nonneg with h | h
        · exact h
        · rw [← h] at hb
          simp at hb
      have hb_lt : b.toReal < sSup (Sec07AdmissibleRadii (S := S) (K := K) (T := T) G z lam j) := by
        rw [← hb_eq] at hb
        exact (ENNReal.ofReal_lt_ofReal_iff hsSup_pos).mp hb
      have hne : (Sec07AdmissibleRadii (S := S) (K := K) (T := T) G z lam j).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        rw [h, Real.sSup_empty] at hsSup_pos
        exact lt_irrefl 0 hsSup_pos
      obtain ⟨s, hs, hsr⟩ := exists_lt_of_lt_csSup hne hb_lt
      refine ⟨⟨s, hs⟩, ?_⟩
      rw [← hb_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by
        have := ENNReal.toReal_nonneg (a := b)
        linarith)).mpr hsr

/-- The extended-real entropy radius: `+∞` at `δ = 0`, and `entropyDropE δ` otherwise. -/
noncomputable def entropyDropEFixed (δ : ℝ) : ℝ≥0∞ :=
  if δ = 0 then ⊤ else ENNReal.ofReal (entropyDropE δ)

/-- The fixed entropy radius is `+∞` at `δ = 0`. -/
theorem entropyDropEFixed_zero : entropyDropEFixed 0 = ⊤ := by
  simp [entropyDropEFixed]

/-- For `δ ≠ 0`, the fixed entropy radius is the `ofReal` of `entropyDropE`. -/
theorem entropyDropEFixed_of_ne_zero {δ : ℝ} (hδ : δ ≠ 0) :
    entropyDropEFixed δ = ENNReal.ofReal (entropyDropE δ) := by
  simp [entropyDropEFixed, hδ]

omit [IsManifold I 1 M] [CompactSpace M] [ConnectedSpace M] in
/-- The weighted `L²` bound for the statement layer's `weightedDefectL2OnSet` at jet order
zero, from a pointwise bound on the intrinsic defect norm.  This is the analytic core of
`lem:extension-L2-defect` on a material set; the remaining geometric input is the identification
of the pulled-back defect with `defectJetNorm`. -/
theorem sec07_weightedDefectL2OnSet_zero_le_of_pointwise
    {g : SmoothRiemannianMetric I M} {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f}
    {ν : Measure M} [IsProbabilityMeasure ν] {Ω : Set M} {B : ℝ}
    (hB : 0 ≤ B) (hΩ : MeasurableSet Ω)
    (hΦ : Measurable (fun y =>
      Ω.indicator (fun y => defectJetNorm (I := I) (M := M) g f hf 0 y) y))
    (h : ∀ y ∈ Ω, defectJetNorm (I := I) (M := M) g f hf 0 y ≤ B) :
    weightedDefectL2OnSet (I := I) (M := M) g f hf Ω 0 ν ≤ B := by
  classical
  have hnonneg : ∀ y, 0 ≤ defectJetNorm (I := I) (M := M) g f hf 0 y := by
    intro y
    unfold defectJetNorm covTensorJetNorm
    exact Real.sqrt_nonneg _
  have h' : ∀ y ∈ Ω, |defectJetNorm (I := I) (M := M) g f hf 0 y| ≤ B := by
    intro y hy
    rw [abs_of_nonneg (hnonneg y)]
    exact h y hy
  have h'' : ∀ x ∈ Ω,
      |Ω.indicator (fun y => defectJetNorm (I := I) (M := M) g f hf 0 y) x| ≤ B := by
    intro x hx
    rw [Set.indicator_of_mem hx]
    exact h' x hx
  have hcore := sec07_sqrt_integral_indicator_sq_le_of_pointwise ν hB hΩ hΦ h''
  have hpt : ∀ x : M,
      Ω.indicator (fun x =>
        (Ω.indicator (fun y => defectJetNorm (I := I) (M := M) g f hf 0 y) x) ^ 2) x =
        (if x ∈ Ω then (defectJetNorm (I := I) (M := M) g f hf 0 x) ^ 2 else 0) := by
    intro x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      simp only [hx, ite_true]
    · rw [Set.indicator_of_notMem hx]
      simp only [hx, ite_false]
  have hIntEq : (∫ x, Ω.indicator (fun x =>
      (Ω.indicator (fun y => defectJetNorm (I := I) (M := M) g f hf 0 y) x) ^ 2) x ∂ν) =
      ∫ x, (if x ∈ Ω then (defectJetNorm (I := I) (M := M) g f hf 0 x) ^ 2 else 0) ∂ν := by
    congr 1
    funext x
    exact hpt x
  rw [hIntEq] at hcore
  simpa [weightedDefectL2OnSet, defectJetNorm, pow_two] using hcore


end GenericTypeI
