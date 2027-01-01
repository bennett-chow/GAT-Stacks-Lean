/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMarginDisc

/-! # Shared disc inputs for distance and potential -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Realize the two differentiability requirements on the same
disc from mere chart integrability of the two observables. -/
def nativeDiscInputsContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]
    (ρ π : Measure E) (C : ℝ), nativeDiscLaw ρ π C →
    ∀ (y : E) (s : ℝ) (f : E → ℂ) (u v : E → ℝ),
    let B := Metric.ball y s
    AnalyticOnNhd ℂ f (Metric.closedBall y s) → (∃ p ∈ B, f p ≠ 0) →
    Measurable u → IntegrableOn u B ρ → Measurable v → IntegrableOn v B ρ →
    ∀ (x d : E) (c e : ℂ), c ≠ 0 → dist x y + ‖c‖ < s →
      let A := fun (b : ℂ) (w : E) => x + c • w + b • (d + e • w)
      ∃ R : ℝ, 0 < R ∧
        let D := Metric.ball (0 : ℂ) R
        let U := fun b => ∫ w, u (A b w) ∂π
        let P := fun b => ∫ w, v (A b w) ∂π
        (∀ᵐ w ∂π, ∀ b ∈ Metric.closedBall (0 : ℂ) R, A b w ∈ B) ∧
        (∀ b ∈ D, ∀ᵐ w ∂π, f (A b w) ≠ 0) ∧
        (∀ b ∈ D, Integrable (fun w => u (A b w)) π) ∧
        ContinuousOn U D ∧ DifferentiableAt ℝ U 0 ∧ ContDiffAt ℝ 2 P 0

open Metric

/-- Both differentiability statements follow on one and the
same parameter disc. No regularity of either observable at the
deleted set is involved. -/
theorem native_disc_inputs : nativeDiscInputsContract := by
  intro E _ _ _ ρ π C hπ y s f u v B hf hw hu hui hv hvi x d c e hc hfit A
  obtain ⟨R, hR, ha, he, hg⟩ :=
    (hπ.2.2.2.2.2.2 y s f hf hw).2 x d c e hc hfit
  obtain ⟨hi, hU⟩ := hg u hu hui
  have hP := (hg v hv hvi).2
  have hn := ball_mem_nhds (0 : ℂ) hR
  exact ⟨R, hR, ha, he, hi, hU.continuousOn,
    (hU.contDiffAt hn).differentiableAt (by simp), (hP.contDiffAt hn).of_le (by simp)⟩

end DifferentialGeometry.PDE.RicciFlow
end
