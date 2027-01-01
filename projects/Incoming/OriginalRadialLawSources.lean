/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRadialLaw
import OriginalAffineLawSources

/-! # A common kernel through analytic deletions -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- The same law works for every chart ball and separator.
The regularity conclusion is almost everywhere at each fixed
center and scale. It need not hold simultaneously in the scale. -/
def nativeChartLawContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ],
    ∃ (η : E → ℝ) (C : ℝ), nativeRadialKernel ρ η C ∧
      let π := ρ.withDensity (fun w => ENNReal.ofReal (η w))
      ∀ (x : E) (c : ℂ), c ≠ 0 →
        let L := fun w : E => x + c • w
        π.map L ≤ ENNReal.ofReal ((‖c‖ ^ Module.finrank ℝ E)⁻¹ * C) •
          ρ.restrict (Metric.ball x ‖c‖) ∧
        ∀ (y : E) (s : ℝ) (f : E → ℂ), dist x y + ‖c‖ < s →
          AnalyticOnNhd ℂ f (Metric.closedBall y s) → (∃ p ∈ Metric.ball y s, f p ≠ 0) →
          ∀ᵐ w ∂π, L w ∈ Metric.ball y s ∧ f (L w) ≠ 0

open Metric

/-- Dominate each translated probability on its own ball.
Use the analytic null-set statement only after fixing that map. -/
theorem native_chart_law : nativeChartLawContract := by
  intro E _ _ _ _ _ ρ _
  obtain ⟨η, C, hη⟩ := native_radial_law ρ
  refine ⟨η, C, hη, ?_⟩
  intro π x c hc L
  let m := ENNReal.ofReal ((‖c‖ ^ Module.finrank ℝ E)⁻¹ * C)
  let B := ball x ‖c‖
  have hm : Measurable L := by unfold L; fun_prop
  have hdom : π.map L ≤ m • ρ.restrict B := by
    have ht := native_affine_law ρ η x c hη.2.1.continuous.measurable hc
    rw [show π.map L = _ from ht, ← withDensity_const,
      ← withDensity_indicator (show MeasurableSet B from measurableSet_ball)]
    apply withDensity_mono
    filter_upwards with z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hη.2.2.1 _).2 (by positivity))
    · rw [indicator_of_notMem hz]
      have hn : 1 ≤ ‖c⁻¹ • (z - x)‖ := by
        rw [norm_smul, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.mpr hc), mul_one,
          ← dist_eq_norm]
        exact not_lt.mp hz
      rw [hη.2.2.2.1 _ hn, mul_zero, ENNReal.ofReal_zero]
  refine ⟨hdom, ?_⟩
  intro y s f hfit hf hw
  have hsub : B ⊆ ball y s := by
    intro z hz
    rw [mem_ball]
    exact (dist_triangle z x y).trans_lt (by linarith [show dist z x < ‖c‖ from hz])
  have hs : 0 < s := by linarith [dist_nonneg (x := x) (y := y), norm_nonneg c]
  have hn : NeZero (ρ (ball y s)) := ⟨(measure_ball_pos ρ y hs).ne'⟩
  have ha : ∀ᵐ z ∂ρ.restrict (ball y s), z ∈ ball y s ∧ f z ≠ 0 := by
    have hreg := Measure.ae_ae_of_ae_prod (native_ae_regular_chords ρ y s f hf hw)
    filter_upwards [hreg] with z hz
    obtain ⟨w, h⟩ := hz.exists
    simpa using h 0 (left_mem_Icc.mpr zero_le_one)
  have hh : ∀ᵐ z ∂ρ.restrict B, z ∈ ball y s ∧ f z ≠ 0 :=
    ha.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  exact ae_of_ae_map hm.aemeasurable
    ((Measure.ae_smul_measure hh m).filter_mono (ae_mono hdom))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_law))

end DifferentialGeometry.PDE.RicciFlow
end
