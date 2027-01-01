/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.GradientAlongCurve
import Mathlib.Tactic

/-! The actual scalar increment on a gradient trajectory is controlled by its unit-length defect. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Along an actual gradient trajectory, failure of the original scalar
increment to equal elapsed time is bounded by its integrated squared-gradient defect. -/
theorem enorm_scalar_increment_sub_time_le_gradient_defect
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ} (hab : a ≤ b)
    (hstay : MapsTo γ (Icc a b) U)
    (hvel : ∀ t ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ) I γ t 1 = gradFun g f (γ t)) :
    ‖f (γ b) - f (γ a) - (b - a)‖ₑ ≤
      ∫⁻ t in Icc a b, ‖g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t)) - 1‖ₑ := by
  let G : ℝ → ℝ := fun t => g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t))
  have hcont : ContinuousOn G (Icc a b) :=
    (contMDiffOn_inner_gradFun g hU hf hf).continuousOn.comp hγ.continuous.continuousOn hstay
  have hi : IntervalIntegrable G volume a b := hcont.intervalIntegrable_of_Icc hab
  have hFTC := integral_inner_grad_velocity_eq_sub g hab hγ (fun t ht =>
    ((hf.contMDiffAt (hU.mem_nhds (hstay ht))).of_le (by simp)))
  have hinc : (∫ t in a..b, G t) = f (γ b) - f (γ a) := by
    rw [← hFTC]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
    change G t = g.inner (γ t) (gradFun g f (γ t)) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
    rw [hvel t ht']
  have heq : f (γ b) - f (γ a) - (b - a) = ∫ t in Ioc a b, G t - 1 := by
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_sub hi
      intervalIntegrable_const, hinc, intervalIntegral.integral_const]
    simp
  rw [heq]
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_set Ioc_subset_Icc_self)
end DifferentialGeometry
