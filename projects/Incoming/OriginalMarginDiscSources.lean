/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMarginDisc
import OriginalRadialLawSources

/-! # One probability for every admissible chart disc -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Choose the law once on the additive volume space. -/
def nativeDiscLawContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ],
    ∃ (π : Measure E) (C : ℝ), nativeDiscLaw ρ π C

open Metric

/-- Apply the margin theorem once. Support comes from the unit
ball, while regularity uses the image law with the parameter
already fixed. The two observables can share this same disc. -/
theorem native_disc_law : nativeDiscLawContract := by
  intro E _ _ _ _ _ ρ _
  obtain ⟨η, C, hη, ht⟩ := native_chart_law ρ
  let π := ρ.withDensity (fun w => ENNReal.ofReal (η w))
  obtain ⟨hc, hd, hn, hz, _, hp, hw, hr⟩ := hη
  refine ⟨π, C, hc, hp, withDensity_absolutelyContinuous _ _, hw, hr,
    fun x c h => (ht x c h).1, ?_⟩
  intro y s f hf hf0 B U
  have hs (g : E → ℝ) (hg : Measurable g) (hi : IntegrableOn g B ρ) :=
    native_law_smoothing ρ y s g η hg hi hd (fun w => (hn w).1) (fun w h => hz w h.le)
  refine ⟨fun g hg hi => (hs g hg hi).2, ?_⟩
  intro x d c e h0 hfit A
  let L := fun z : ℂ => (x + z • d, c + z * e)
  obtain ⟨R, hR, ha, hcomp⟩ := native_margin_disc y s x d c e h0 hfit
  refine ⟨R, hR, ?_⟩
  intro D
  have he (z : ℂ) (w : E) : A z w = (L z).1 + (L z).2 • w := by
    simp only [A, L, smul_add, add_smul, mul_smul]
    abel
  have hl (z : ℂ) (hz : z ∈ D) : L z ∈ U := (ha z (ball_subset_closedBall hz)).1
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hw] with w hw'
    exact fun z hz => ((ha z hz).2 w).2 hw'.le
  · intro z hz
    have h := (ht (L z).1 (L z).2 (hl z hz).1).2 y s f (hl z hz).2 hf hf0
    filter_upwards [h] with w hw'
    rw [he]
    exact hw'.2
  · intro g hg hi
    obtain ⟨hj, hm⟩ := hs g hg hi
    simp only [he]
    exact ⟨fun z hz => (hj (L z) (hl z hz)).1, hcomp _ hm⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_law))

end DifferentialGeometry.PDE.RicciFlow
end
