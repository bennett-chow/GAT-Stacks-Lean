/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact

/-! # Compact convergence of the physical entropy integrand -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy.Closing

/-- Uniform scalar and Jacobian bounds on a finite region suffice for any
continuous scalar transform, including the entropy transform at zero. -/
theorem compact_scalar_transform_integral_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (u j : ℕ → X → ℝ) (v k : X → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    {C D : ℝ}
    (hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (u n) μ ∧ AEStronglyMeasurable (j n) μ)
    (hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, |u n x| ≤ C ∧ |j n x| ≤ D)
    (hu : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hj : ∀ᵐ x ∂μ, Tendsto (fun n => j n x) atTop (𝓝 (k x))) :
    Tendsto (fun n => ∫ x, f (u n x) * j n x ∂μ) atTop
      (𝓝 (∫ x, f (v x) * k x ∂μ)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (-C) C)).bddAbove_image
    hf.norm.continuousOn
  let A := max M 0
  have hA : 0 ≤ A := le_max_right _ _
  have hfBound (y : ℝ) (hy : |y| ≤ C) : ‖f y‖ ≤ A :=
    (hM ⟨y,abs_le.mp hy,rfl⟩).trans (le_max_left _ _)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => A * D)
  · filter_upwards [hmeas] with n hn
    exact (hf.comp_aestronglyMeasurable hn.1).mul hn.2
  · filter_upwards [hbound] with n hn
    filter_upwards [hn] with x hx
    rw [norm_mul,Real.norm_eq_abs (j n x)]
    exact mul_le_mul (hfBound _ hx.1) hx.2 (abs_nonneg _) hA
  · exact integrable_const _
  · filter_upwards [hu,hj] with x hx hy
    exact (hf.continuousAt.tendsto.comp hx).mul hy

/-- The normalized entropy transform is continuous even at zero density. -/
theorem continuous_regularNash_entropy_transform (c : ℝ) :
    Continuous (fun z : ℝ => (-Real.log z - c) * z) := by
  have h := Real.continuous_mul_log.neg.sub
    ((continuous_const : Continuous (fun _ : ℝ => c)).mul continuous_id)
  convert h using 1
  ext z
  change (-Real.log z - c) * z = -(z * Real.log z) - c * z
  ring

end RicciFlow.VolumeDichotomy.Closing
