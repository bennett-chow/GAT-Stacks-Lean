/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineLaw

/-! # One radial law at all admissible scales -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A smooth probability kernel with one plateau and an exact
outer support bound. The normalization uses the given volume. -/
def nativeRadialKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace E] (ρ : Measure E) (η : E → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ContDiff ℝ ∞ η ∧ (∀ w, 0 ≤ η w ∧ η w ≤ C) ∧
  (∀ w, 1 ≤ ‖w‖ → η w = 0) ∧ (∀ w, ‖w‖ ≤ 1 / 2 → η w = C) ∧
  let π := ρ.withDensity (fun w => ENNReal.ofReal (η w))
  IsProbabilityMeasure π ∧ (∀ᵐ w ∂π, ‖w‖ < 1) ∧
  ∀ a : ℂ, ‖a‖ = 1 → MeasurePreserving (fun w : E => a • w) π π

/-- Choose the density before centers, scales and chart observables. -/
def nativeRadialLawContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ],
    ∃ (η : E → ℝ) (C : ℝ), nativeRadialKernel ρ η C

open Metric

/-- Normalize a compact profile of the squared norm. The original
complex norm is used both for the cutoff and the rotation law. -/
theorem native_radial_law : nativeRadialLawContract := by
  intro E _ _ _ _ _ ρ _
  let g := fun w : E => Real.smoothTransition (2 * (1 - ‖w‖ ^ 2))
  have hd : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℂ)))
  have hn (w) : 0 ≤ g w := Real.smoothTransition.nonneg _
  have hz (w : E) (h : 1 ≤ ‖w‖) : g w = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have ho (w : E) (h : ‖w‖ ≤ 1 / 2) : g w = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])
  have hcs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) 1)
    (fun w hw => mem_closedBall_zero_iff.mpr (le_of_not_gt fun hh => hw (hz w hh.le)))
  have hi : Integrable g ρ := hd.continuous.integrable_of_hasCompactSupport hcs
  have hI := integral_pos_of_integrable_nonneg_nonzero (x := (0 : E))
    hd.continuous hi hn (by rw [ho 0 (by simp)]; norm_num)
  let C := (∫ w, g w ∂ρ)⁻¹
  let η := fun w => C * g w
  have hc : 0 < C := inv_pos.mpr hI
  have hm : ContDiff ℝ ∞ η := contDiff_const.mul hd
  have hp (w) : 0 ≤ η w := mul_nonneg hc.le (hn w)
  have he (w : E) (h : 1 ≤ ‖w‖) : η w = 0 := by simp [η, hz w h]
  refine ⟨η, C, hc, hm, fun w => ⟨hp w, mul_le_of_le_one_right hc.le
    (Real.smoothTransition.le_one _)⟩, he, fun w h => ?_, ?_⟩
  · simp [η, ho w h]
  intro π
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · have hη : Integrable η ρ := hi.const_mul C
    have h1 : ∫ w, η w ∂ρ = 1 := by
      unfold η
      rw [integral_const_mul, inv_mul_cancel₀ hI.ne']
    unfold π
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hη (ae_of_all _ hp), h1, ENNReal.ofReal_one]
  · apply (ae_withDensity_iff hm.continuous.measurable.ennreal_ofReal).2
    filter_upwards with w hw
    exact lt_of_not_ge fun h => hw (by rw [he w h, ENNReal.ofReal_zero])
  · intro a ha
    refine ⟨by fun_prop, ?_⟩
    have ht := native_affine_law ρ η 0 a hm.continuous.measurable
      (norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero))
    simpa [π, η, g, norm_smul, ha] using ht

end DifferentialGeometry.PDE.RicciFlow
end
