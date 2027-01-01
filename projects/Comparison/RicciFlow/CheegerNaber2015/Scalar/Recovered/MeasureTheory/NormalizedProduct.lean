/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalProbability

/-!
# Marginals of normalized product restrictions

The normalized restriction is Mathlib's conditional measure `ProbabilityTheory.cond`.
The transverse factor cancels whenever its set has positive finite measure.
No density or noncollapse hypothesis is required on that measure.
-/

open Set MeasureTheory
open scoped ENNReal ProbabilityTheory
namespace ProbabilityTheory

/-- Conditioning a product on a rectangle and taking the first marginal gives
the first measure conditioned on its own set. -/
theorem map_fst_cond_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (A : Set X) (S : Set Y)
    (hS0 : ν S ≠ 0) (hSfin : ν S ≠ ⊤) :
    Measure.map Prod.fst ((μ.prod ν)[|A ×ˢ S]) = μ[|A] := by
  unfold cond
  ext T hT
  rw [Measure.map_apply measurable_fst hT, Measure.smul_apply,
    Measure.restrict_apply (measurable_fst hT), Measure.smul_apply, Measure.restrict_apply hT]
  have hset : Prod.fst ⁻¹' T ∩ (A ×ˢ S) = (T ∩ A) ×ˢ S := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    tauto
  rw [hset, Measure.prod_prod, Measure.prod_prod]
  change (μ A * ν S)⁻¹ * (μ (T ∩ A) * ν S) = (μ A)⁻¹ * μ (T ∩ A)
  calc
    _ = (μ (T ∩ A) * ν S) / (μ A * ν S) := by rw [div_eq_mul_inv, mul_comm]
    _ = μ (T ∩ A) / μ A := ENNReal.mul_div_mul_right _ _ hS0 hSfin
    _ = _ := by rw [div_eq_mul_inv, mul_comm]
/-- Local proportionality on the conditioning set cancels after normalization.
No global proportionality or finite total mass is required. -/
theorem cond_eq_of_restrict_eq_smul
    {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) (A : Set Ω)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcfin : c ≠ ⊤)
    (h : μ.restrict A = c • ν.restrict A) :
    μ[|A] = ν[|A] := by
  have hmass : μ A = c * ν A := by
    simpa using congrArg (fun ρ : Measure Ω => ρ univ) h
  rw [cond, cond, hmass, h, smul_smul]
  congr 1
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hcfin), mul_assoc, mul_comm (ν A)⁻¹ c, ← mul_assoc,
    ENNReal.inv_mul_cancel hc0 hcfin, one_mul]
end ProbabilityTheory
