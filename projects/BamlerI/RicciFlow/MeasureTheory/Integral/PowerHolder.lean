/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.PowerNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! # Power norm identities and weighted Holder bounds -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
/-- Holder bounds a weighted quadratic product by its actual power norms. -/
lemma integral_rpow_mul_sq_le_lpNorm {f G : X → ℝ}
    (hf : Continuous f) (hfpos : ∀ x, 0 < f x) (hG0 : ∀ x, 0 ≤ G x)
    {q : ℝ} (hq : 2 < q) (hG : MemLp G (ENNReal.ofReal q) μ) :
    (∫ x, (f x) ^ (q - 2) * (G x) ^ 2 ∂μ) ≤
      (lpNorm f (ENNReal.ofReal q) μ) ^ (q - 2) *
        (lpNorm G (ENNReal.ofReal q) μ) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hexp : (q / (q - 2)).HolderConjugate (q / 2) := by
    refine ⟨?_, div_pos hq0 hq2, by positivity⟩
    field_simp
    ring
  have hfm : MemLp (fun x => (f x) ^ (q - 2)) (ENNReal.ofReal (q / (q - 2))) μ :=
    (hf.rpow_const (fun x => Or.inl (hfpos x).ne')).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgm : MemLp (fun x => (G x) ^ 2) (ENNReal.ofReal (q / 2)) μ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simpa only [ENNReal.toReal_ofNat, ENNReal.ofReal_ofNat, Real.rpow_two,
      Real.norm_eq_abs, sq_abs] using hG.norm_rpow_div (2 : ENNReal)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hexp
    (Eventually.of_forall (fun x => Real.rpow_nonneg (hfpos x).le (q - 2)))
    (Eventually.of_forall (fun x => sq_nonneg (G x))) hfm hgm
  have hfexp (x : X) : ((f x) ^ (q - 2)) ^ (q / (q - 2)) = (f x) ^ q := by
    rw [← Real.rpow_mul (hfpos x).le]
    congr 1
    field_simp
  have hgexp (x : X) : ((G x) ^ 2) ^ (q / 2) = (G x) ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hG0 x)]
    congr 1
    ring
  simp_rw [hfexp, hgexp] at hh
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
      hG.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  simp_rw [Real.norm_eq_abs, abs_of_pos (hfpos _), abs_of_nonneg (hG0 _)]
  have hfint : 0 ≤ ∫ x, (f x) ^ q ∂μ := integral_nonneg (fun x => Real.rpow_nonneg (hfpos x).le q)
  have hgint : 0 ≤ ∫ x, (G x) ^ q ∂μ := integral_nonneg (fun x => Real.rpow_nonneg (hG0 x) q)
  rw [← Real.rpow_mul hfint, ← Real.rpow_two, ← Real.rpow_mul hgint]
  convert hh using 1
  congr 2
  all_goals field_simp
end MeasureTheory

namespace MeasureTheory
/-- For a positive real exponent, the seminorm power equals the power integral.
This identity also respects totalization and does not itself imply integrability. -/
lemma lpNorm_rpow_eq_integral_of_nonneg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (h0 : ∀ x, 0 ≤ f x)
    {p : ℝ} (hp : 0 < p) :
    (lpNorm f (ENNReal.ofReal p) μ) ^ p = ∫ x, (f x) ^ p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
  rw [← Real.rpow_mul (integral_nonneg (fun x => Real.rpow_nonneg (h0 x) p)),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
end MeasureTheory
