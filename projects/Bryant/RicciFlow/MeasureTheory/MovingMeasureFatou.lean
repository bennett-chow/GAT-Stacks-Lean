/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # One-sided transfer of moments from lower bounds on open superlevel masses -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace MeasureTheory.Measure

/-- A layer-cake form of Fatou's inequality for observables on different measure spaces.
Only an eventual lower bound for strict superlevel masses is needed. -/
theorem lintegral_le_liminf_of_superlevel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : ℕ → Measure Y) (f : X → ℝ) (g : ℕ → Y → ℝ)
    (hf : 0 ≤ᵐ[μ] f) (hm : AEMeasurable f μ)
    (hg : ∀ᶠ n in atTop, (0 ≤ᵐ[ν n] g n) ∧ AEMeasurable (g n) (ν n))
    (h : ∀ a : ℝ, 0 < a → ∀ q : ℝ≥0, (q : ℝ≥0∞) < μ {x | a < f x} →
      ∀ᶠ n in atTop, (q : ℝ≥0∞) ≤ ν n {y | a < g n y}) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (g n y) ∂ν n) atTop := by
  let D := fun n (a : ℝ) => ν n {y | a < g n y}
  have hmono (n : ℕ) : Antitone (D n) := fun _ _ hab =>
    measure_mono fun _ hy => hab.trans_lt hy
  rw [lintegral_eq_lintegral_meas_lt μ hf hm]
  calc
    _ ≤ ∫⁻ a in Ioi (0 : ℝ), liminf (fun n => D n a) atTop := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      apply le_of_forall_lt_imp_le_of_dense
      intro b hb
      lift b to ℝ≥0 using ne_top_of_lt hb
      exact le_liminf_of_le (by isBoundedDefault) (h a ha b hb)
    _ ≤ liminf (fun n => ∫⁻ a in Ioi (0 : ℝ), D n a) atTop :=
      lintegral_liminf_le fun n => (hmono n).measurable
    _ = _ := by
      apply liminf_congr
      filter_upwards [hg] with n hn
      exact (lintegral_eq_lintegral_meas_lt (ν n) hn.1 hn.2).symm

end MeasureTheory.Measure
