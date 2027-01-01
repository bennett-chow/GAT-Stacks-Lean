/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingFinite
import RicciFlow.MeasureTheory.Measure.CouplingMap
import RicciFlow.MeasureTheory.WassersteinOne.Primal
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Transport controlled by a common part

Keep the common submeasure on the diagonal and transport only the residual
mass. A diameter bound controls its cost, without optimal transport duality.
-/

open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- On a space of diameter at most `D`, a common submeasure controls the
transport distance by `D` times the mass not shared. -/
theorem wassersteinOnePrimal_le_of_common_submeasure
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (μ ν : ProbabilityMeasure X) (ρ : Measure X)
    (hρμ : ρ ≤ (μ : Measure X)) (hρν : ρ ≤ (ν : Measure X))
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D) :
    wassersteinOnePrimal μ ν ≤ D * (1 - ρ Set.univ) := by
  let : IsFiniteMeasure ρ := isFiniteMeasure_of_le (μ : Measure X) hρμ
  let a := (μ : Measure X) - ρ
  let b := (ν : Measure X) - ρ
  have hm : a Set.univ = b Set.univ := by
    dsimp [a,b]
    rw [Measure.sub_apply MeasurableSet.univ hρμ, Measure.sub_apply MeasurableSet.univ hρν]
    simp
  let Q := (a Set.univ)⁻¹ • a.prod b
  have hQ : Q.IsCoupling a b := Measure.isCoupling_inv_smul_prod a b hm
  have hc : (Q + ρ.map (fun x => (x,x))).IsCoupling (μ : Measure X) (ν : Measure X) := by
    have h := hQ.add (Measure.isCoupling_diagonal ρ)
    simpa only [a, b, Measure.sub_add_cancel_of_le hρμ, Measure.sub_add_cancel_of_le hρν] using h
  calc
    _ ≤ ∫⁻ p, edist p.1 p.2 ∂(Q + ρ.map (fun x => (x,x))) := wassersteinOnePrimal_le_cost μ ν hc
    _ = ∫⁻ p, edist p.1 p.2 ∂Q := by
      rw [lintegral_add_measure, lintegral_map measurable_edist (by fun_prop)]
      simp
    _ ≤ ∫⁻ _ : X × X, D ∂Q := lintegral_mono fun p => hD _ _
    _ = D * (1 - ρ Set.univ) := by
      rw [lintegral_const, ← Measure.fst_univ, hQ.fst_eq]
      dsimp [a]
      rw [Measure.sub_apply MeasurableSet.univ hρμ]
      simp

end MeasureTheory.ProbabilityMeasure
