/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.InfSingleton
import RicciFlow.MeasureTheory.WassersteinOne.CommonPart
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Transport convergence on a finite space

Convergence of the finitely many atomic masses gives convergence in the primal
transport distance. The proof uses common submeasures and finite diameter,
without invoking Kantorovich--Rubinstein duality.
-/

open Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Convergence of all singleton masses on a finite metric space implies
convergence in the coupling-infimum Wasserstein distance. -/
theorem tendsto_wassersteinOnePrimal_of_tendsto_singletons
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] [Finite X]
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : ∀ x : X, Tendsto (fun i => (μs i : Measure X) {x}) l (𝓝 ((μ : Measure X) {x}))) :
    Tendsto (fun i => wassersteinOnePrimal (μs i) μ) l (𝓝 0) := by
  classical
  let := Fintype.ofFinite X
  let ρ (i : ι) : Measure X := (μs i : Measure X) ⊓ (μ : Measure X)
  have hρ : Tendsto (fun i => ρ i Set.univ) l (𝓝 1) := by
    have h := tendsto_finsetSum Finset.univ
      (fun x _ => (hμ x).min (tendsto_const_nhds (x := (μ : Measure X) {x})))
    simpa only [← Measure.inf_apply_singleton, min_self, sum_measure_singleton,
      Finset.coe_univ, measure_univ] using h
  let D := Metric.ediam (Set.univ : Set X)
  have hD : D ≠ ∞ := Set.finite_univ.isBounded.ediam_ne_top
  have ht : Tendsto (fun i => D * (1 - ρ i Set.univ)) l (𝓝 0) := by
    have hs := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hρ
      (Or.inl (by norm_num))
    simpa using ENNReal.Tendsto.const_mul (a := D) hs (Or.inr hD)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun i => wassersteinOnePrimal_le_of_common_submeasure
      (μs i) μ (ρ i) inf_le_left inf_le_right
      (fun x y => Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)))

end MeasureTheory.ProbabilityMeasure
