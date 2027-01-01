/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Summable dyadic distributions and their moment bound -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
namespace RicciFlow.Analysis.Sobolev

/-- Bounded coefficients with an eventually zero positive tail give an
absolutely summable two-sided geometric series when the base exceeds one. -/
theorem summable_zpow_mul_of_bounded_of_eventually_zero {v : ℤ → ℝ} {w A : ℝ}
    (hw : 1 < w) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ A)
    (hz : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → v n = 0) :
    Summable (fun k : ℤ => w ^ k * v k) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · obtain ⟨N, hN⟩ := hz
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    rw [hN n (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)), mul_zero]
  · have hgeom := (summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith : 0 ≤ w))
      ((inv_lt_one₀ (by linarith : 0 < w)).2 hw)).mul_right A
    apply hgeom.of_nonneg_of_le
    · intro n
      exact mul_nonneg (zpow_nonneg (by linarith) _) (hv _).1
    · intro n
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact mul_le_mul_of_nonneg_left (hv _).2 (pow_nonneg (inv_nonneg.mpr (by linarith)) _)

/-- The weighted dyadic strict-superlevel volumes of an upper-bounded test with
finite support measure are summable, for every positive exponent. -/
theorem summable_dyadic_superlevel_volume {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} {q : ℝ} (hq : 0 < q)
    (hfinite : μ (Function.support f) ≠ ⊤) (hbound : ∃ B : ℝ, ∀ x, f x ≤ B) :
    Summable (fun k : ℤ => (2 ^ q) ^ k * μ.real {x | (2 : ℝ) ^ k < f x}) := by
  apply summable_zpow_mul_of_bounded_of_eventually_zero
    (Real.one_lt_rpow (by norm_num) hq)
    (A := μ.real (Function.support f))
  · intro k
    refine ⟨measureReal_nonneg, measureReal_mono ?_ hfinite⟩
    intro x hx
    exact (lt_trans (zpow_pos (by norm_num) k) hx).ne'
  · obtain ⟨B, hB⟩ := hbound
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
    refine ⟨N, fun n hn => ?_⟩
    have hp : B < (2 : ℝ) ^ n := hN.trans_le
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)
    have hempty : {x | (2 : ℝ) ^ (n : ℤ) < f x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [zpow_natCast] at hx
      exact (not_lt_of_ge (hB x)) (hp.trans hx)
    rw [hempty, measureReal_empty]

/-- The positive moment is bounded by the full weighted dyadic distribution.
The proof supplies integrability and permits level sets of positive measure. -/
theorem integral_rpow_le_dyadic_superlevel_sum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    {q : ℝ} (hq : 0 < q) (hfinite : μ (Function.support f) ≠ ⊤)
    (hbound : ∃ B : ℝ, ∀ x, f x ≤ B) :
    Integrable (fun x => f x ^ q) μ ∧
      (∫ x, f x ^ q ∂μ) ≤
        4 ^ q * ∑' k : ℤ, (2 ^ q) ^ k * μ.real {x | (2 : ℝ) ^ k < f x} := by
  let w : ℝ := 2 ^ q
  let S : ℤ → Set X := fun k => {x | (2 : ℝ) ^ k < f x}
  let F : ℤ → X → ℝ := fun k => (S k).indicator (fun _ => w ^ k)
  let G : X → ℝ≥0∞ := fun x => ∑' k, ENNReal.ofReal (F k x)
  let b : ℤ → ℝ := fun k => w ^ k * μ.real (S k)
  have hw : 0 < w := Real.rpow_pos_of_pos (by norm_num) q
  have hS (k : ℤ) : MeasurableSet (S k) := measurableSet_lt measurable_const hm
  have hsub (k : ℤ) : S k ⊆ Function.support f := fun x hx =>
    (lt_trans (zpow_pos (by norm_num) k) hx).ne'
  have hfin (k : ℤ) : μ (S k) ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono (hsub k))
  have hFm (k : ℤ) : Measurable (F k) := measurable_const.indicator (hS k)
  have hF0 (k : ℤ) (x : X) : 0 ≤ F k x :=
    Set.indicator_nonneg (fun _ _ => (zpow_pos hw k).le) x
  have hFi (k : ℤ) : Integrable (F k) μ := by
    apply (integrable_indicator_iff (hS k)).2
    exact integrableOn_const (hfin k)
  have hFb (k : ℤ) : (∫ x, F k x ∂μ) = b k := by
    rw [integral_indicator (hS k), setIntegral_const]
    simp only [smul_eq_mul, b, mul_comm]
  have hb : ∀ k, 0 ≤ b k := fun k => mul_nonneg (zpow_pos hw k).le measureReal_nonneg
  have hbs : Summable b := summable_dyadic_superlevel_volume μ hq hfinite hbound
  have hGm : Measurable G := Measurable.tsum (fun k => (hFm k).ennreal_ofReal)
  have hGint : (∫⁻ x, G x ∂μ) = ENNReal.ofReal (∑' k, b k) := by
    rw [lintegral_tsum (fun k => (hFm k).ennreal_ofReal.aemeasurable),
      ENNReal.ofReal_tsum_of_nonneg hb hbs]
    apply tsum_congr
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi k)
      (Eventually.of_forall (hF0 k)), hFb]
  have hGfin : (∫⁻ x, G x ∂μ) ≠ ⊤ := by rw [hGint]; exact ENNReal.ofReal_ne_top
  have hGae := ae_lt_top hGm hGfin
  have hGi := integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hGfin
  have hpoint : ∀ᵐ x ∂μ, f x ^ q ≤ 4 ^ q * (G x).toReal := by
    filter_upwards [hGae] with x hx
    by_cases hz : f x = 0
    · rw [hz, Real.zero_rpow hq.ne']
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) ENNReal.toReal_nonneg
    · have hpos : 0 < f x := lt_of_le_of_ne (h0 x) (Ne.symm hz)
      let m := Int.log 2 (f x)
      let k := m - 1
      have hlow : (2 : ℝ) ^ m ≤ f x := Int.zpow_log_le_self (by decide) hpos
      have hhigh : f x < (2 : ℝ) ^ (m + 1) := Int.lt_zpow_succ_log_self (by decide) (f x)
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ k := by
        have he : m = k + 1 := by dsimp [k]; omega
        rw [he, zpow_add₀ (by norm_num)]
        simp only [zpow_one, mul_comm]
      have hpow' : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ k := by
        rw [zpow_add₀ (by norm_num), zpow_one, hpow]
        ring
      have hmem : x ∈ S k := by
        change (2 : ℝ) ^ k < f x
        have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) k
        rw [hpow] at hlow
        linarith
      have hFk : F k x = w ^ k := Set.indicator_of_mem hmem _
      have hsingle : w ^ k ≤ (G x).toReal := by
        have hh := ENNReal.toReal_mono hx.ne
          (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (F j x)) k)
        rwa [hFk, ENNReal.toReal_ofReal (zpow_pos hw k).le] at hh
      have hpower : f x ^ q ≤ 4 ^ q * w ^ k := by
        have hh := Real.rpow_le_rpow (h0 x) (hhigh.le.trans_eq hpow') hq.le
        rw [Real.mul_rpow (by norm_num) (zpow_pos (by norm_num) k).le,
          ← Real.rpow_zpow_comm (by norm_num) q k] at hh
        exact hh
      exact hpower.trans (mul_le_mul_of_nonneg_left hsingle (Real.rpow_nonneg (by norm_num) _))
  have hfi : Integrable (fun x => f x ^ q) μ := by
    apply (hGi.const_mul (4 ^ q)).mono'
      (((Real.continuous_rpow_const hq.le).measurable.comp hm).aestronglyMeasurable)
    filter_upwards [hpoint] with x hx
    change |f x ^ q| ≤ _
    rw [abs_of_nonneg (Real.rpow_nonneg (h0 x) q)]
    exact hx
  refine ⟨hfi, ?_⟩
  have hi := integral_mono_ae hfi (hGi.const_mul (4 ^ q)) hpoint
  rw [integral_const_mul, integral_toReal hGm.aemeasurable hGae, hGint,
    ENNReal.toReal_ofReal (tsum_nonneg hb)] at hi
  exact hi

end RicciFlow.Analysis.Sobolev
