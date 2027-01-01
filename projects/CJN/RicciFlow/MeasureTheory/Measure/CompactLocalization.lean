/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Topology.UrysohnsLemma

/-! Continuous compact localization turns convergence against compactly
supported tests into weak convergence of finite measures. This avoids
restricting weak limits across boundaries that may carry mass. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology CompactlySupported

namespace MeasureTheory
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Finite localization by a nonnegative continuous compactly supported function. -/
def compactLocalization (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (χ : C_c(X, ℝ≥0)) : FiniteMeasure X :=
  ⟨μ.withDensity (fun x => (χ x : ℝ≥0∞)), isFiniteMeasure_withDensity (by
    rw [lintegral_coe_eq_integral χ (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (χ.hasCompactSupport.comp_left (show ((0 : ℝ≥0) : ℝ) = 0 from rfl)))]
    exact ENNReal.coe_ne_top)⟩

/-- Convergence on compactly supported tests implies weak convergence after
multiplication by a fixed continuous compactly supported cutoff. -/
theorem tendsto_compactLocalization {L : Filter ι}
    {μ : Measure X} {μs : ι → Measure X}
    [IsFiniteMeasureOnCompacts μ] [∀ i, IsFiniteMeasureOnCompacts (μs i)]
    (hμ : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂μs i) L
      (𝓝 (∫⁻ x, f x ∂μ))) (χ : C_c(X, ℝ≥0)) :
    Tendsto (fun i => compactLocalization (μs i) χ) L (𝓝 (compactLocalization μ χ)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  let g : C_c(X, ℝ≥0) := ⟨⟨fun x => χ x * f x, χ.continuous.mul f.continuous⟩,
    χ.hasCompactSupport.mul_right⟩
  have hg := hμ g
  simp only [compactLocalization, FiniteMeasure.toMeasure]
  simp only [lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop : Measurable (fun x => (χ x : ℝ≥0∞)))
    (by fun_prop : Measurable (fun x => (f x : ℝ≥0∞)))]
  simpa only [g, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
    ENNReal.coe_mul, Pi.mul_apply] using hg

/-- A cutoff bounded by one only decreases mass. -/
theorem compactLocalization_le (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (χ : C_c(X, ℝ≥0)) (hχ : ∀ x, χ x ≤ 1) :
    (compactLocalization μ χ : Measure X) ≤ μ := by
  change μ.withDensity _ ≤ μ
  calc
    _ ≤ μ.withDensity 1 := withDensity_mono
      (Eventually.of_forall (fun x => by
        change (χ x : ℝ≥0∞) ≤ (1 : ℝ≥0∞)
        exact_mod_cast hχ x))
    _ = _ := withDensity_one

/-- Localization agrees with the original measure where the cutoff is one. -/
theorem compactLocalization_restrict (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (χ : C_c(X, ℝ≥0)) {S : Set X} (hS : MeasurableSet S)
    (hχ : EqOn χ 1 S) :
    (compactLocalization μ χ : Measure X).restrict S = μ.restrict S := by
  change (μ.withDensity _).restrict S = _
  rw [restrict_withDensity hS]
  calc
    _ = (μ.restrict S).withDensity 1 := withDensity_congr_ae (by
      filter_upwards [ae_restrict_mem hS] with x hx
      simp only [hχ hx, Pi.one_apply, ENNReal.coe_one])
    _ = _ := withDensity_one

/-- On a measurable set where the cutoff is one, its localized mass is unchanged. -/
theorem compactLocalization_apply (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (χ : C_c(X, ℝ≥0)) {S : Set X} (hS : MeasurableSet S)
    (hχ : EqOn χ 1 S) : (compactLocalization μ χ : Measure X) S = μ S := by
  have h := congrArg (fun ν : Measure X => ν S) (compactLocalization_restrict μ χ hS hχ)
  simpa only [Measure.restrict_apply hS, inter_self] using h

omit [MeasurableSpace X] [BorelSpace X] in
/-- Nonnegative compact cutoffs retain an interior compact set exactly. -/
theorem exists_compactCutoff [R1Space X] [LocallyCompactSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : C_c(X, ℝ≥0), EqOn χ 1 K ∧ tsupport χ ⊆ U ∧ ∀ x, χ x ≤ 1 := by
  obtain ⟨f, hfK, hfcomp, hfsupp, hfb⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  let g : C_c(X, ℝ) := ⟨f, hfcomp⟩
  refine ⟨g.nnrealPart, ?_, ?_, ?_⟩
  · intro x hx
    change Real.toNNReal (f x) = 1
    rw [hfK hx]
    simp
  · exact (tsupport_comp_subset (g := Real.toNNReal) Real.toNNReal_zero g).trans hfsupp
  · intro x
    change Real.toNNReal (f x) ≤ 1
    exact (Real.toNNReal_le_toNNReal (hfb x).2).trans_eq (by simp)

end MeasureTheory
