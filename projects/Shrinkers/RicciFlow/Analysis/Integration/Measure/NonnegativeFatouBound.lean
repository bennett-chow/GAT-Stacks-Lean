/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integrable nonnegative limits under a common mass bound -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace RicciFlow.Analysis.Integration.Measure

/-- A pointwise limit of measurable nonnegative functions with a common finite
mass bound is measurable and integrable with the same bound. No monotonicity,
finite ambient measure, or dominating integrable function is required. -/
theorem nonnegative_limit_integrable_of_mass_bound
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (f : ℕ → α → ℝ) (v : α → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i, Measurable (f i)) (hp : ∀ i x, 0 ≤ f i x)
    (hb : ∀ i, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ≤ ENNReal.ofReal B)
    (hv : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (v x))) :
    Measurable v ∧ (∀ x, 0 ≤ v x) ∧ Integrable v μ ∧ (∫ x, v x ∂μ) ≤ B := by
  have hvm : Measurable v := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hv)
  have hvp (x : α) : 0 ≤ v x := ge_of_tendsto (hv x)
    (Eventually.of_forall fun i => hp i x)
  have he (x : α) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hv x)
  have hf : (∫⁻ x, ENNReal.ofReal (v x) ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun i => ENNReal.ofReal (f i x)) atTop ∂μ := by
        apply lintegral_congr
        intro x
        exact (he x).liminf_eq.symm
      _ ≤ liminf (fun i => ∫⁻ x, ENNReal.ofReal (f i x) ∂μ) atTop :=
        lintegral_liminf_le (fun i => (hm i).ennreal_ofReal)
      _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le'
        (Eventually.of_forall hb).frequently
  have hi : Integrable v μ :=
    (lintegral_ofReal_ne_top_iff_integrable hvm.aestronglyMeasurable
      (Eventually.of_forall hvp)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  refine ⟨hvm, hvp, hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hvp)] at hf
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hf

end RicciFlow.Analysis.Integration.Measure
