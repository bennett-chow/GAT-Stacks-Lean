/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSignedKernel
import OriginalRadialTraceSources

/-! # Smooth joint center and scale kernel -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Express the translated dilation with respect to a fixed
chart measure. No regularity of the integrand beyond local
integrability on this ball is required. -/
def nativeChartKernelContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) (y : E) (s : ℝ)
    (f η : E → ℝ), IntegrableOn f (Metric.ball y s) ρ → ContDiff ℝ ∞ η →
    let B := Metric.ball y s
    let U := {a : E × ℂ | a.2 ≠ 0}
    let G := fun (a : E × ℂ) (z : E) =>
      (‖a.2‖ ^ Module.finrank ℝ E)⁻¹ * η (a.2⁻¹ • (z - a.1))
    (∀ a ∈ U, IntegrableOn (fun z => f z * G a z) B ρ) ∧
    ContDiffOn ℝ ∞ (fun a => ∫ z in B, f z * G a z ∂ρ) U

open Metric

/-- Restrict to the intended open chart ball first. Passing to
its compact closure for the parameter integral adds no mass. -/
theorem native_chart_kernel : nativeChartKernelContract := by
  intro E _ _ _ _ _ ρ y s f η hf hη B U G
  let K := closedBall y s
  let μ := ρ.restrict B
  have he : μ.restrict K = μ := by
    unfold μ
    rw [Measure.restrict_restrict isClosed_closedBall.measurableSet,
      inter_eq_right.mpr ball_subset_closedBall]
  have hi : IntegrableOn f K μ := by rw [IntegrableOn, he]; exact hf
  have hU : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
  have hg : ContDiffOn ℝ ∞ (fun a : (E × ℂ) × E => G a.1 a.2) (U ×ˢ univ) := by
    intro a ha
    have hn : a.1.2 ≠ 0 := ha.1
    have hd : ContDiffAt ℝ ∞ (fun b : (E × ℂ) × E => b.1.2) a := by fun_prop
    have h₁ := ((hd.norm ℝ hn).pow (Module.finrank ℝ E)).inv
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    have h₂ := hη.contDiffAt.comp a ((hd.inv hn).smul
      (show ContDiffAt ℝ ∞ (fun b : (E × ℂ) × E => b.2 - b.1.1) a by fun_prop))
    exact (h₁.mul h₂).contDiffWithinAt
  obtain ⟨hj, hh⟩ := native_signed_kernel μ K U f _ (isCompact_closedBall _ _) hU hi hg
  simp only [IntegrableOn, he] at hj hh
  exact ⟨hj, hh⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_kernel))

end DifferentialGeometry.PDE.RicciFlow
end
