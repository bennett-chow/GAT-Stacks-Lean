/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChordMeasure
import OriginalRegularChordsSources

/-! # Integrating the length estimate on regular chords -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- T is the nonnegative integrable chart trace. The pointwise
length inequality is required only for whole regular chords.
The bound C may absorb the squared chart diameter. -/
def nativeIntegratedChordsContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (y : E) (r : ℝ) (f : E → ℂ), AnalyticOnNhd ℂ f (Metric.closedBall y r) →
    (∃ p ∈ Metric.ball y r, f p ≠ 0) →
    ∀ (u T : E → ℝ) (C : ℝ), Measurable u → Measurable T → 0 ≤ C →
    let B := Metric.ball y r
    let ν := ρ.restrict B
    (∀ᵐ x ∂ν, 0 ≤ T x) → Integrable T ν →
    (∀ p q : E, (∀ t ∈ Icc (0 : ℝ) 1,
        p + (t : ℂ) • (q - p) ∈ B ∧ f (p + (t : ℂ) • (q - p)) ≠ 0) →
      (u q - u p) ^ 2 ≤ C * ∫ t in Icc (0 : ℝ) 1, T (p + (t : ℂ) • (q - p))) →
    Integrable (fun a : E × E => (u a.2 - u a.1) ^ 2) (ν.prod ν) ∧
    (∫ a, (u a.2 - u a.1) ^ 2 ∂ν.prod ν) ≤
      C * ((2 : ℝ) ^ Module.finrank ℝ E * ρ.real B) * ∫ z, T z ∂ν

/-- The analytic separator supplies whole regular chords for product
almost every pair. Pushforward domination proves the required product
integrability without assuming a bound for the trace along every line. -/
theorem native_integrated_chords : nativeIntegratedChordsContract := by
  intro E _ _ _ _ _ ρ _ y r f hf hw u T C hu hT hC B ν ht hi hlen
  let τ := volume.restrict (Icc (0 : ℝ) 1)
  let g := fun a : (E × E) × ℝ => a.1.1 + a.2 • (a.1.2 - a.1.1)
  let F := fun (a : E × E) (t : ℝ) => T (a.1 + t • (a.2 - a.1))
  let K := ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * ρ B
  have hb : ρ B ≠ ⊤ := measure_ball_ne_top
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb
  have hτ : IsFiniteMeasure τ := by unfold τ; infer_instance
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb
  have hg : Measurable g := by unfold g; fun_prop
  have hdom : Measure.map g ((ν.prod ν).prod τ) ≤ K • ν :=
    native_chord_measure ρ B Metric.isOpen_ball.measurableSet (convex_ball _ _) hb
  have hint : Integrable (Function.uncurry F) ((ν.prod ν).prod τ) :=
    ((hi.smul_measure hK).mono_measure hdom).comp_measurable hg
  have hsum : (∫ a, ∫ t, F a t ∂τ ∂ν.prod ν) ≤
      ((2 : ℝ) ^ Module.finrank ℝ E * ρ.real B) * ∫ z, T z ∂ν := by
    have h := integral_mono_measure hdom (Measure.ae_smul_measure ht K) (hi.smul_measure hK)
    rw [integral_map hg.aemeasurable hT.aestronglyMeasurable, integral_smul_measure,
      smul_eq_mul] at h
    have hk : K.toReal = (2 : ℝ) ^ Module.finrank ℝ E * ρ.real B := by
      unfold K
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rfl
    rw [hk] at h
    rw [integral_integral hint]
    exact h
  let V := fun a : E × E => (u a.2 - u a.1) ^ 2
  have hle : ∀ᵐ a ∂ν.prod ν, V a ≤ C * ∫ t, F a t ∂τ :=
    (native_ae_regular_chords ρ y r f hf hw).mono fun a ha => hlen _ _ ha
  have hc := hint.integral_prod_left.const_mul C
  have hv : Integrable V (ν.prod ν) := by
    have hm : Measurable V := by unfold V; fun_prop
    refine hc.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hle] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ V a from sq_nonneg _)]
    exact ha
  refine ⟨hv, (integral_mono_ae hv hc hle).trans ?_⟩
  rw [integral_const_mul, mul_assoc C]
  exact mul_le_mul_of_nonneg_left hsum hC

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_integrated_chords))

end DifferentialGeometry.PDE.RicciFlow
end
