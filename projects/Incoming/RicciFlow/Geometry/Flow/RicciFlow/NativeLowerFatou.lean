/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import RicciFlow.Geometry.Flow.RicciFlow.NativeQuadraticCutoff

/-! # A lower limit under a uniform integral bound -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Allow the actual pointwise limit to dominate the target.
A common exceptional set in the filter parameter is not required. -/
def nativeLowerFatouContract : Prop :=
  ∀ {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated] (G : ι → X → ℝ) (L : X → ℝ) (b : ℝ),
    Measurable L → (∀ᵐ x ∂μ, 0 ≤ L x) →
    (∀ᶠ i in l, Integrable (G i) μ ∧ (∀ᵐ x ∂μ, 0 ≤ G i x) ∧ (∫ x, G i x ∂μ) ≤ b) →
    (∀ᵐ x ∂μ, ∃ a : ℝ, L x ≤ a ∧ Tendsto (fun i => G i x) l (𝓝 a)) →
    Integrable L μ ∧ (∫ x, L x ∂μ) ≤ b

open scoped ENNReal

/-- Select a single sequence of valid integral estimates.
The pointwise limits may exceed the prescribed lower values. -/
theorem native_lower_fatou : nativeLowerFatouContract := by
  intro X ι _ μ l _ _ G L b hm hn hg ht
  obtain ⟨s, hs, hp⟩ := exists_seq_forall_of_frequently hg.frequently
  have hb : 0 ≤ b := (integral_nonneg_of_ae (hp 0).2.1).trans (hp 0).2.2
  let F := fun n x => ENNReal.ofReal (G (s n) x)
  have hF (n) : AEMeasurable (F n) μ := (hp n).1.aemeasurable.ennreal_ofReal
  have hle : (∫⁻ x, ENNReal.ofReal (L x) ∂μ) ≤ ENNReal.ofReal b := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hF).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [ht] with x hx
      obtain ⟨a, ha, hax⟩ := hx
      exact (ENNReal.ofReal_le_ofReal ha).trans_eq
        (ENNReal.tendsto_ofReal (hax.comp hs)).liminf_eq.symm
    · refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
      unfold F
      rw [← ofReal_integral_eq_lintegral_ofReal (hp n).1 (hp n).2.1]
      exact ENNReal.ofReal_le_ofReal (hp n).2.2
  have hi : Integrable L μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ENNReal.ofReal_le_ofReal_iff hb] at hle
  exact ⟨hi, hle⟩

end DifferentialGeometry.PDE.RicciFlow
end
