/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Disjointed
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Gluing nonnegative integration formulas across a measurable countable cover -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RicciFlow.Analysis.Integration.Measure

/-- A local nonnegative integration formula on a countable measurable cover
extends to its union. Disjointification prevents double counting. Measurability
of the resulting parameter integral is part of the conclusion. No finite-mass
assumption is used. -/
theorem lintegral_disintegration_of_countable_cover
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (η : Measure Y) (ν : Y → Measure X) (a : X → ℝ≥0∞)
    (U : ℕ → Set X) (hU : ∀ i, MeasurableSet (U i))
    (hlocal : ∀ i, ∀ w : X → ℝ≥0∞, Measurable w →
      Measurable (fun y => ∫⁻ x in U i, w x ∂ν y) ∧
      (∫⁻ x in U i, a x * w x ∂μ) = ∫⁻ y, ∫⁻ x in U i, w x ∂ν y ∂η)
    {w : X → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun y => ∫⁻ x in ⋃ i, U i, w x ∂ν y) ∧
      (∫⁻ x in ⋃ i, U i, a x * w x ∂μ) =
        ∫⁻ y, ∫⁻ x in ⋃ i, U i, w x ∂ν y ∂η := by
  classical
  let D := disjointed U
  have hD (i : ℕ) : MeasurableSet (D i) := MeasurableSet.disjointed hU i
  have hsub (i : ℕ) : D i ⊆ U i := disjointed_subset U i
  have hd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed U
  have hcov : ⋃ i, D i = ⋃ i, U i := iUnion_disjointed
  have hp (i : ℕ) :
      Measurable (fun y => ∫⁻ x in D i, w x ∂ν y) ∧
      (∫⁻ x in D i, a x * w x ∂μ) = ∫⁻ y, ∫⁻ x in D i, w x ∂ν y ∂η := by
    obtain ⟨hm, he⟩ := hlocal i ((D i).indicator w) (hw.indicator (hD i))
    have hprod : (fun x => a x * (D i).indicator w x) =
        (D i).indicator (fun x => a x * w x) := by
      funext x
      exact (Set.indicator_mul_right (D i) a w).symm
    simp only [hprod, setLIntegral_indicator (hD i), inter_eq_left.mpr (hsub i)] at hm he
    exact ⟨hm, he⟩
  have hm : Measurable (fun y => ∑' i, ∫⁻ x in D i, w x ∂ν y) :=
    Measurable.tsum (fun i => (hp i).1)
  have hfib (y : Y) : (∫⁻ x in ⋃ i, U i, w x ∂ν y) =
      ∑' i, ∫⁻ x in D i, w x ∂ν y := by
    rw [← hcov]
    exact lintegral_iUnion hD hd w
  constructor
  · simpa only [hfib] using hm
  · rw [← hcov, lintegral_iUnion hD hd]
    calc
      (∑' i, ∫⁻ x in D i, a x * w x ∂μ) =
          ∑' i, ∫⁻ y, ∫⁻ x in D i, w x ∂ν y ∂η := by
        apply tsum_congr
        intro i
        exact (hp i).2
      _ = ∫⁻ y, ∑' i, ∫⁻ x in D i, w x ∂ν y ∂η :=
        (lintegral_tsum (fun i => (hp i).1.aemeasurable)).symm
      _ = _ := by
        apply lintegral_congr
        intro y
        exact (lintegral_iUnion hD hd w).symm

end RicciFlow.Analysis.Integration.Measure
