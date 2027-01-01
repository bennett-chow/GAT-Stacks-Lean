/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A nonzero weighted probability limit determines both its weights
and normalized probabilities. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace MeasureTheory.ProbabilityMeasure

private theorem normalize_smul_toFiniteMeasure
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] (P : ProbabilityMeasure Y)
    {a : ℝ≥0} (ha : a ≠ 0) : (a • P.toFiniteMeasure).normalize = P := by
  have hm : (a • P.toFiniteMeasure).mass = a := by
    simp only [FiniteMeasure.mass, FiniteMeasure.smul_apply, smul_eq_mul,
      ProbabilityMeasure.toFiniteMeasure_apply_eq_apply, ProbabilityMeasure.coeFn_univ, mul_one]
  have hn : a • P.toFiniteMeasure ≠ 0 := by
    rw [← FiniteMeasure.mass_nonzero_iff, hm]
    exact ha
  apply ProbabilityMeasure.eq_of_forall_apply_eq
  intro s _
  rw [FiniteMeasure.normalize_eq_of_nonzero _ hn, hm]
  simp only [FiniteMeasure.smul_apply, smul_eq_mul,
    ProbabilityMeasure.toFiniteMeasure_apply_eq_apply, inv_mul_cancel_left₀ ha]

theorem tendsto_of_smul_toFiniteMeasure_tendsto
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [Nonempty Y]
    {ι : Type*} {l : Filter ι} (P : ι → ProbabilityMeasure Y) (w : ι → ℝ≥0)
    {μ : FiniteMeasure Y} (hμ : Tendsto (fun i => w i • (P i).toFiniteMeasure) l (𝓝 μ))
    (hne : μ ≠ 0) :
    Tendsto w l (𝓝 μ.mass) ∧ Tendsto P l (𝓝 μ.normalize) := by
  have hw : Tendsto w l (𝓝 μ.mass) := by
    simpa only [FiniteMeasure.mass, FiniteMeasure.smul_apply, smul_eq_mul,
      ProbabilityMeasure.toFiniteMeasure_apply_eq_apply, ProbabilityMeasure.coeFn_univ, mul_one]
      using hμ.mass
  refine ⟨hw, ?_⟩
  have hevent : ∀ᶠ i in l, w i ≠ 0 :=
    hw.eventually (eventually_ne_nhds (μ.mass_nonzero_iff.mpr hne))
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto hμ hne
  apply hn.congr'
  filter_upwards [hevent] with i hi
  exact normalize_smul_toFiniteMeasure (P i) hi
end MeasureTheory.ProbabilityMeasure
