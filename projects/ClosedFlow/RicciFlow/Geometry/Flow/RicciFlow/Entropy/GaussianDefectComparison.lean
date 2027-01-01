/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # A bounded-weight Gaussian comparison from the potential defect

The actual canonical density and probability measure control a Gaussian-weighted
integral on any subset. This is the exponential comparison after `eq_tdw0_small`
in Bamler III, arXiv:2009.03243v2, `Lem_lower_bound_WW`, retaining the actual upper
potential bound on the nonzero weight support.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

private theorem exp_neg_le_exp_sub_add_abs {q : ℝ} (hq : 0 ≤ q) (f W : ℝ) :
    Real.exp (-q) ≤ Real.exp (W - f) + |f - q - W| := by
  let d := f - q - W
  by_cases hd : d ≤ 0
  · have he : Real.exp (-q) ≤ Real.exp (W - f) :=
      Real.exp_le_exp.mpr (by dsimp [d] at hd; linarith)
    linarith [abs_nonneg (f - q - W)]
  · have hd0 : 0 ≤ d := le_of_not_ge hd
    have he1 : Real.exp (-q) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hq)
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) (Real.exp_pos (-q)).le
    have hprod : Real.exp (-q) * Real.exp (-d) = Real.exp (W - f) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [d]
      ring
    rw [hprod] at he
    have hm := mul_le_mul_of_nonneg_right he1 hd0
    have ha : |f - q - W| = d := abs_of_nonneg hd0
    rw [ha]
    nlinarith

/-- A continuous weight bounded by `C` gives a Gaussian integral bound from the
actual canonical probability and potential defect. The set need not be measurable,
the center and potential bound may have either sign, and `C` may be zero. -/
theorem setIntegral_mul_perelmanDensity_le_of_potential_defect
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) {f Q v : X → ℝ}
    (hf : Continuous f) (hQ : Continuous Q) (hv : Continuous v)
    (hQ0 : ∀ x, 0 ≤ Q x) {C B W δ : ℝ} (hC : 0 ≤ C)
    (hvC : ∀ x, v x ∈ Set.Icc (0 : ℝ) C)
    (hfB : ∀ x, v x ≠ 0 → f x ≤ B)
    (hprob : IsProbabilityMeasure (perelmanWeightedMeasure μ n 1 f))
    (hdef : (∫ x, |f x - Q x - W| ∂perelmanWeightedMeasure μ n 1 f) ≤ δ)
    (s : Set X) :
    (∫ x in s, v x * perelmanDensity n 1 Q x ∂μ) ≤
      C * (Real.exp W + Real.exp B * δ) := by
  let ν := perelmanWeightedMeasure μ n 1 f
  let : IsProbabilityMeasure ν := hprob
  let p := perelmanDensityPrefactor n 1
  let ρ := perelmanDensity n 1 f
  let γ := perelmanDensity n 1 Q
  let d := fun x => |f x - Q x - W|
  let R := fun x => C * (Real.exp W + Real.exp B * d x)
  have hp : 0 < p := prefactor_pos n (by norm_num)
  have hρ : Continuous ρ := continuous_const.mul (Real.continuous_exp.comp hf.neg)
  have hγ : Continuous γ := continuous_const.mul (Real.continuous_exp.comp hQ.neg)
  have hd : Continuous d := ((hf.sub hQ).sub continuous_const).abs
  have hR : Continuous R := continuous_const.mul (continuous_const.add (continuous_const.mul hd))
  have hρ0 (x : X) : 0 ≤ ρ x := mul_nonneg hp.le (Real.exp_pos _).le
  have hγ0 (x : X) : 0 ≤ γ x := mul_nonneg hp.le (Real.exp_pos _).le
  have hR0 (x : X) : 0 ≤ R x := mul_nonneg hC
    (add_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))
  have hDI : Integrable d ν := hd.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hδ : 0 ≤ δ := (integral_nonneg (fun x => abs_nonneg (f x - Q x - W))).trans hdef
  have hleftI : Integrable (fun x => v x * γ x) μ :=
    (hv.mul hγ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrightI : Integrable (fun x => R x * ρ x) μ :=
    (hR.mul hρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp (a : ℝ) (x : X) : p * Real.exp (a - f x) = Real.exp a * ρ x := by
    rw [show a - f x = a + -f x by ring, Real.exp_add]
    dsimp only [ρ, perelmanDensity, p]
    ring
  have hpoint (x : X) : v x * γ x ≤ R x * ρ x := by
    by_cases hvx : v x = 0
    · rw [hvx, zero_mul]
      exact mul_nonneg (hR0 x) (hρ0 x)
    · have hpref : p ≤ Real.exp B * ρ x := by
        rw [← hexp B x]
        exact le_mul_of_one_le_right hp.le
          (by simpa using Real.exp_le_exp.mpr (sub_nonneg.mpr (hfB x hvx)))
      have hbase := mul_le_mul_of_nonneg_left (exp_neg_le_exp_sub_add_abs (hQ0 x) (f x) W) hp.le
      rw [mul_add, hexp W x] at hbase
      have hsmall : γ x ≤ (Real.exp W + Real.exp B * d x) * ρ x := by
        change p * Real.exp (-Q x) ≤ _
        nlinarith only [hbase, mul_le_mul_of_nonneg_right hpref (abs_nonneg (f x - Q x - W))]
      calc
        v x * γ x ≤ v x * ((Real.exp W + Real.exp B * d x) * ρ x) :=
          mul_le_mul_of_nonneg_left hsmall (hvC x).1
        _ ≤ C * ((Real.exp W + Real.exp B * d x) * ρ x) :=
          mul_le_mul_of_nonneg_right (hvC x).2
            (mul_nonneg (add_nonneg (Real.exp_pos _).le
              (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))) (hρ0 x))
        _ = R x * ρ x := by dsimp only [R]; ring
  have hconvert : (∫ x, R x * ρ x ∂μ) = ∫ x, R x ∂ν := by
    symm
    change (∫ x, R x ∂μ.withDensity (fun x => ENNReal.ofReal (ρ x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofReal (hρ0 x), smul_eq_mul, mul_comm]
  calc
    (∫ x in s, v x * γ x ∂μ) ≤ ∫ x, v x * γ x ∂μ :=
      setIntegral_le_integral hleftI (Filter.Eventually.of_forall fun x =>
        mul_nonneg (hvC x).1 (hγ0 x))
    _ ≤ ∫ x, R x * ρ x ∂μ := integral_mono hleftI hrightI hpoint
    _ = ∫ x, R x ∂ν := hconvert
    _ = C * (Real.exp W + Real.exp B * ∫ x, d x ∂ν) := by
      dsimp only [R]
      rw [integral_const_mul, integral_add (integrable_const _) (hDI.const_mul _),
        integral_const_mul]
      simp
    _ ≤ C * (Real.exp W + Real.exp B * δ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hdef (Real.exp_pos B).le)) hC

end DifferentialGeometry.PDE.RicciFlow.Entropy
