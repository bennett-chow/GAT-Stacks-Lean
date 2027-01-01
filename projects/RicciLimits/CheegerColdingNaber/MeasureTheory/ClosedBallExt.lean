/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Closed-ball determination through canonical Vitali differentiation.
The sum measure supplies one dominating doubling reference measure, so no
absolute-continuity hypothesis between the two original measures is needed. -/

noncomputable section
namespace MeasureTheory.Measure
open Set Filter Metric
open scoped Topology ENNReal
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- A uniformly locally doubling locally finite measure is determined by its
positive-radius closed-ball masses among locally finite Borel measures. -/
theorem eq_of_closedBall_eq_of_isUnifLocDoubling
    (μ ν : Measure X) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    [IsUnifLocDoublingMeasure μ]
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (closedBall x r) = ν (closedBall x r)) : μ = ν := by
  let ρ := μ + ν
  let : IsLocallyFiniteMeasure ρ := ⟨fun x => by
    obtain ⟨U, hU, hμU⟩ := IsLocallyFiniteMeasure.finiteAtNhds (μ := μ) x
    obtain ⟨W, hW, hνW⟩ := IsLocallyFiniteMeasure.finiteAtNhds (μ := ν) x
    refine ⟨U ∩ W, inter_mem hU hW, ?_⟩
    change μ (U ∩ W) + ν (U ∩ W) < ∞
    exact ENNReal.add_lt_top.mpr
      ⟨(measure_mono inter_subset_left).trans_lt hμU,
        (measure_mono inter_subset_right).trans_lt hνW⟩⟩
  have hρball (x : X) {r : ℝ} (hr : 0 < r) : ρ (closedBall x r) = 2 * μ (closedBall x r) := by
    simp only [ρ, Measure.add_apply, ← hball x r hr, two_mul]
  let : IsUnifLocDoublingMeasure ρ := ⟨by
    obtain ⟨C, hC⟩ := IsUnifLocDoublingMeasure.exists_measure_closedBall_le_mul μ
    refine ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with r hr hrpos x
    rw [hρball x (mul_pos (by norm_num) hrpos), hρball x hrpos]
    calc
      2 * μ (closedBall x (2 * r)) ≤ 2 * (C * μ (closedBall x r)) :=
        mul_le_mul' le_rfl (hr x)
      _ = C * (2 * μ (closedBall x r)) := by ring⟩
  let V := IsUnifLocDoublingMeasure.vitaliFamily ρ 0
  have hderiv : μ.rnDeriv ρ =ᵐ[ρ] ν.rnDeriv ρ := by
    filter_upwards [V.ae_tendsto_rnDeriv μ, V.ae_tendsto_rnDeriv ν] with x hμ hν
    have hballs := IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt ρ
      (K := 0) (fun _ : ℝ => x) id tendsto_id
      (Eventually.of_forall fun r => mem_closedBall_self (by simp))
    have heq : (fun r : ℝ => μ (closedBall x r) / ρ (closedBall x r)) =ᶠ[𝓝[>] 0]
        (fun r : ℝ => ν (closedBall x r) / ρ (closedBall x r)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [hball x r hr]
    exact tendsto_nhds_unique ((hμ.comp hballs).congr' heq) (hν.comp hballs)
  have hμρ : μ ≪ ρ := (show μ ≤ ρ from fun S => by
    change μ S ≤ μ S + ν S
    exact le_add_right le_rfl).absolutelyContinuous
  have hνρ : ν ≪ ρ := (show ν ≤ ρ from fun S => by
    change ν S ≤ μ S + ν S
    exact le_add_left le_rfl).absolutelyContinuous
  rw [← μ.withDensity_rnDeriv_eq ρ hμρ, ← ν.withDensity_rnDeriv_eq ρ hνρ]
  exact withDensity_congr_ae hderiv
end MeasureTheory.Measure

namespace MeasureTheory.Measure
open Set Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- An isometric equivalence preserving positive-radius closed-ball masses
preserves a locally finite uniformly locally doubling Borel measure. -/
theorem map_isometryEquiv_eq_of_closedBall
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (e : X ≃ᵢ X)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (closedBall (e x) r) = μ (closedBall x r)) :
    μ.map e = μ := by
  let : IsLocallyFiniteMeasure (μ.map e) := ⟨fun x => by
    obtain ⟨U, hx, hU, hfinite⟩ := μ.exists_isOpen_measure_lt_top (e.symm x)
    have ho : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU
    refine ⟨e '' U, ho.mem_nhds ⟨e.symm x, hx, e.apply_symm_apply x⟩, ?_⟩
    rw [Measure.map_apply e.continuous.measurable ho.measurableSet,
      Set.preimage_image_eq U e.injective]
    exact hfinite⟩
  symm
  apply eq_of_closedBall_eq_of_isUnifLocDoubling μ (μ.map e)
  intro x r hr
  rw [Measure.map_apply e.continuous.measurable measurableSet_closedBall, e.preimage_closedBall]
  simpa only [e.apply_symm_apply] using hball (e.symm x) r hr
end MeasureTheory.Measure
