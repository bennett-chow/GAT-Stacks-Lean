/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.FiniteApproximation
import RicciFlow.MeasureTheory.Measure.CouplingGraph

/-! # Finite approximation for truncated distance costs -/

open Set Filter
open scoped ENNReal
namespace MeasureTheory
/-- A probability measure admits finite-range approximation with truncated distance cost
at most ε + Rδ, without any moment hypothesis. -/
theorem exists_simpleFunc_truncated_cost_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) (x₀ : X)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ≥0∞) (hδ : 0 < δ) (R : ℝ≥0∞) :
    ∃ f : SimpleFunc X X,
      (∫⁻ x, min (edist x (f x)) R ∂(μ : Measure X)) ≤ ENNReal.ofReal ε + R*δ := by
  obtain ⟨f,U,hU,_,hmass,hnear,_,_⟩ :=
    exists_simpleFunc_approximation μ x₀ ε hε δ hδ
  refine ⟨f,?_⟩
  have hgood : (∫⁻ x in U, min (edist x (f x)) R ∂(μ : Measure X)) ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ ∫⁻ _ in U, ENNReal.ofReal ε ∂(μ : Measure X) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
        exact (min_le_left _ _).trans (by
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (hnear x hx))
      _ = ENNReal.ofReal ε * (μ : Measure X) U := by simp
      _ ≤ ENNReal.ofReal ε * 1 :=
        mul_le_mul_of_nonneg_left prob_le_one (show 0 ≤ ENNReal.ofReal ε from bot_le)
      _ = ENNReal.ofReal ε := mul_one _
  have hbad : (∫⁻ x in Uᶜ, min (edist x (f x)) R ∂(μ : Measure X)) ≤ R*δ := by
    calc
      _ ≤ ∫⁻ _ in Uᶜ, R ∂(μ : Measure X) := lintegral_mono (fun _ => min_le_right _ _)
      _ = R * (μ : Measure X) Uᶜ := by simp
      _ ≤ R*δ := mul_le_mul_of_nonneg_left hmass.le (show 0 ≤ R from bot_le)
  rw [← lintegral_add_compl _ hU.measurableSet]
  exact add_le_add hgood hbad
/-- A finite-range approximation has an actual graph coupling with truncated distance cost
at most ε + Rδ and exact marginals. -/
theorem exists_simpleFunc_truncated_cost_coupling
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) (x₀ : X)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ≥0∞) (hδ : 0 < δ) (R : ℝ≥0∞) :
    ∃ (f : SimpleFunc X X) (q : Measure (X × X)),
      q.IsCoupling (μ : Measure X) (μ.map f : Measure X) ∧
      (∫⁻ p, min (edist p.1 p.2) R ∂q) ≤ ENNReal.ofReal ε + R*δ := by
  obtain ⟨f,hf⟩ := exists_simpleFunc_truncated_cost_le μ x₀ ε hε δ hδ R
  refine ⟨f,(μ : Measure X).map (fun x => (x,f x)),Measure.isCoupling_graph _ f.measurable,?_⟩
  have hm : Measurable (fun x : X => (x, f x)) := by fun_prop
  rw [lintegral_map (by fun_prop) hm]
  exact hf
end MeasureTheory
