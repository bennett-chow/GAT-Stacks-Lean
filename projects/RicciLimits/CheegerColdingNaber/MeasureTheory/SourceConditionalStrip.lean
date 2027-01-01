/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.ConditionalMap
import CheegerColdingNaber.MeasureTheory.NormalizedProduct
import CheegerColdingNaber.MeasureTheory.WeakConditioning

/-! Original weighted pushforwards give positive finite source boxes
and uniform conditional strips. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace ProbabilityTheory

/-- Positive finite source weights cancel after conditioning on an actual map
preimage inside the original source domain. -/
theorem map_cond_inter_preimage_eq_weighted_cond
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {F : X → Y} (hF : Measurable F)
    {K : Set X} {A : Set Y} (hA : MeasurableSet A)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcfin : c ≠ ⊤) :
    (μ[|K ∩ F ⁻¹' A]).map F = (c • (μ.restrict K).map F)[|A] := by
  have hcond : (μ.restrict K)[|F ⁻¹' A] = μ[|K ∩ F ⁻¹' A] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond,
      Measure.restrict_apply (hF hA), Measure.restrict_restrict (hF hA), inter_comm]
  rw [← hcond, map_cond_preimage _ hF hA]
  symm
  exact cond_eq_of_restrict_eq_smul _ _ A hc0 hcfin (Measure.restrict_smul _ _ _)
end ProbabilityTheory

namespace MeasureTheory
/-- Unconditioned weak convergence through the original weighted maps gives
uniform relative strips on the actual source preimages, with eventual positive mass. -/
theorem eventually_source_conditional_product_strip_lt_uniform_on_compact
    {Y : Type*} [Nonempty Y] [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [SFinite ν] (S : Set Y) (hS : MeasurableSet S)
    (hS0 : ν S ≠ 0) (hSfin : ν S ≠ ⊤)
    {μs : ℕ → FiniteMeasure (ℝ × Y)} {μ : FiniteMeasure (ℝ × Y)}
    (hconv : Tendsto μs atTop (𝓝 μ)) (a L : ℝ) (hL : 0 < L)
    (hfront : (μ : Measure (ℝ × Y)) (frontier (Ioo (a - L) (a + L) ×ˢ S)) = 0)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcfin : c ≠ ⊤)
    (hprod : (μ : Measure (ℝ × Y)).restrict (Ioo (a - L) (a + L) ×ˢ S) =
      c • (volume.prod ν).restrict (Ioo (a - L) (a + L) ×ˢ S))
    (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] (ρ : ∀ i, Measure (X i))
    (W : ∀ i, Set (X i)) (F : ∀ i, X i → ℝ × Y) (hF : ∀ i, Measurable (F i))
    (w : ℕ → ℝ≥0∞) (hw0 : ∀ i, w i ≠ 0) (hwfin : ∀ i, w i ≠ ⊤)
    (hmap : ∀ i, (μs i : Measure (ℝ × Y)) = w i • ((ρ i).restrict (W i)).map (F i))
    {K : Set ℝ} (hK : IsCompact K) (r : ℝ) (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      let A := W i ∩ (F i) ⁻¹' (Ioo (a - L) (a + L) ×ˢ S)
      ρ i A ≠ 0 ∧ ρ i A ≠ ⊤ ∧ ∀ t ∈ K,
        (ρ i)[|A] {x | |(F i x).1 - t| ≤ r} < ENNReal.ofReal (r / L + ε) := by
  let A := Ioo (a - L) (a + L) ×ˢ S
  have hA : MeasurableSet A := measurableSet_Ioo.prod hS
  have hmass : (μ : Measure (ℝ × Y)) A = c * (volume.prod ν) A := by
    simpa only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] using
      congrArg (fun m : Measure (ℝ × Y) => m univ) hprod
  have hApos : μ A ≠ 0 := by
    apply ENNReal.coe_ne_zero.mp
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hmass]
    apply mul_ne_zero hc0
    rw [Measure.prod_prod, Real.volume_Ioo]
    exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) hS0
  have hpos := (FiniteMeasure.tendsto_apply_of_null_frontier hconv hfront).eventually
    (eventually_ne_nhds hApos)
  have hstrip := FiniteMeasure.eventually_conditional_product_strip_lt_uniform_on_compact
    ν S hS0 hSfin hconv a L hL hfront hc0 hcfin hprod hK r hr hε
  filter_upwards [hpos, hstrip] with i hi hs
  let B := W i ∩ (F i) ⁻¹' A
  have hweighted : (μs i : Measure (ℝ × Y)) A = w i * ρ i B := by
    rw [hmap i, Measure.smul_apply, Measure.map_apply (hF i) hA,
      Measure.restrict_apply ((hF i) hA), inter_comm]
    rfl
  have hB0 : ρ i B ≠ 0 := by
    have hne : (μs i : Measure (ℝ × Y)) A ≠ 0 := by
      simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using ENNReal.coe_ne_zero.mpr hi
    intro hz
    rw [hweighted, hz, mul_zero] at hne
    exact hne rfl
  have hBfin : ρ i B ≠ ⊤ := by
    have hne : (μs i : Measure (ℝ × Y)) A ≠ ⊤ := measure_ne_top _ _
    intro ht
    rw [hweighted, ht, ENNReal.mul_top (hw0 i)] at hne
    exact hne rfl
  refine ⟨hB0, hBfin, ?_⟩
  intro t ht
  have hcond : ((ρ i)[|B]).map (F i) =
      (((μs i).restrict A).normalize : Measure (ℝ × Y)) := by
    rw [FiniteMeasure.toMeasure_normalize_restrict_eq_cond _ _ hi, hmap i]
    exact map_cond_inter_preimage_eq_weighted_cond (ρ i) (hF i) hA (hw0 i) (hwfin i)
  have hstripset : MeasurableSet {z : ℝ × Y | |z.1 - t| ≤ r} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have H := hs t ht
  rw [← hcond, Measure.map_apply (hF i) hstripset] at H
  exact H
end MeasureTheory
