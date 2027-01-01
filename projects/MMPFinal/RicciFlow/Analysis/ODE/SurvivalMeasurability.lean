/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.SurvivalWeight
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint measurability of explicit survival weights

Both orientations of the time integral are handled by measurable
subgraphs. No global boundedness or finite spatial measure is needed.
This result is measurability only; ODE and loss identities have separate
continuity and integrability hypotheses.
-/

noncomputable section
open MeasureTheory
namespace ODE
/-- A jointly measurable killing rate gives jointly measurable exponential weights. -/
theorem measurable_survivalWeight_parameter
    {A : Type*} [MeasurableSpace A] {k : ℝ × A → ℝ} (hk : Measurable k) :
    Measurable (fun p : ℝ × A => survivalWeight (fun s => k (s, p.2)) p.1) := by
  let f : (ℝ × A) × ℝ → ℝ := fun q => k (q.2, q.1.2)
  have hf : Measurable f := hk.comp (measurable_snd.prodMk measurable_fst.snd)
  have hS : MeasurableSet {q : (ℝ × A) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hT : MeasurableSet {q : (ℝ × A) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ 0} :=
    (measurableSet_lt measurable_fst.fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hA := ((hf.indicator hS).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  have hB := ((hf.indicator hT).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  change Measurable (fun p : ℝ × A =>
    ∫ u : ℝ, (Set.Ioc 0 p.1).indicator (fun u => k (u, p.2)) u) at hA
  change Measurable (fun p : ℝ × A =>
    ∫ u : ℝ, (Set.Ioc p.1 0).indicator (fun u => k (u, p.2)) u) at hB
  simp only [integral_indicator measurableSet_Ioc] at hA hB
  exact Real.measurable_exp.comp (hA.sub hB).neg
end ODE

