/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceChord
import OriginalSliceHessianSources

/-! # Potential control of the two distance errors -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Pair integral and translation bound on the same chart, with
no trace or integrability premise on the distance function.
The pole can be any point of the metric completion. -/
def nativePotentialSmoothingContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (y : E) (s A : ℝ) (f : E → ℂ) (v : E → ℝ), 0 < s → Measurable v →
    AnalyticOnNhd ℂ f (Metric.closedBall y s) → (∃ p ∈ Metric.ball y s, f p ≠ 0) →
    let B := Metric.ball y s
    let U := Metric.ball y (2 * s)
    let S := {x | x ∈ B ∧ f x ≠ 0}
    (∃ M : ℝ, ∀ x ∈ U, 0 ≤ A - v x ∧ A - v x ≤ M) →
    (∀ d : E, ‖d‖ = 1 → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball y (3 * s / 2),
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r) →
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {W : Type*} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
      [RegularSpace W] [PreconnectedSpace W] (h : SmoothRiemannianMetric 𝓘(ℝ, V) W)
      (F : E → W),
      let H := fun x d =>
        let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x d
        h.inner (F x) Y Y
      (∀ x ∈ S, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F x ∧ ContDiffAt ℝ 2 v x ∧
        ∀ d : E, let Q := fderiv ℝ (fderiv ℝ v) x
                 H x d = (Q d d + Q (Complex.I • d) (Complex.I • d)) / 2) →
      let : PseudoMetricSpace W := h.toPseudoMetricSpace
      ∀ (z : Completion W) (u : E → ℝ), Measurable u →
        (∀ x ∈ S, u x = dist z (F x : Completion W)) →
        let σ := ρ.restrict B
        let J := (2 : ℝ) ^ Module.finrank ℝ E
        let D := 2 * (Module.finrank ℝ E : ℝ) * ∫ x in U, |v x - A| ∂ρ
        Integrable u σ ∧
        Integrable (fun a : E × E => (u a.2 - u a.1) ^ 2) (σ.prod σ) ∧
        (∫ a, (u a.2 - u a.1) ^ 2 ∂σ.prod σ) ≤ 4 * (J * ρ.real B) * D ∧
        ∀ (K : Set E) (t : ℝ) (π : Measure E) [IsProbabilityMeasure π],
          MeasurableSet K → K ⊆ B → 0 < t → π ≪ ρ →
          (∀ᵐ w ∂π, ‖w‖ ≤ 1 ∧ ∀ p ∈ K, p + t • w ∈ B) →
          let P := fun p => ∫ w, u (p + t • w) ∂π
          IntegrableOn (fun p => (u p - P p) ^ 2) K ρ ∧
          (∫ p in K, (u p - P p) ^ 2 ∂ρ) ≤ t ^ 2 * (D / s ^ 2)

open Metric

private theorem integrable_of_pair_sq {E : Type*} [MeasurableSpace E]
    {σ : Measure E} [IsFiniteMeasure σ] [NeZero σ] (u : E → ℝ) (hu : Measurable u)
    (hi : Integrable (fun a : E × E => (u a.2 - u a.1) ^ 2) (σ.prod σ)) :
    Integrable u σ := by
  obtain ⟨p, hp⟩ := hi.prod_right_ae.exists
  have ht : Integrable (fun w => u w - u p) σ :=
    ((memLp_two_iff_integrable_sq
      (hu.sub measurable_const).aestronglyMeasurable).mpr hp).integrable (by norm_num)
  refine (ht.add (integrable_const (u p))).congr (ae_of_all _ fun w => ?_)
  exact sub_add_cancel (u w) (u p)

/-- Use one real trace for both integrals. The diameter costs
a factor four for pairs. Translations use their own radius. -/
theorem native_potential_smoothing : nativePotentialSmoothingContract := by
  intro E _ _ _ _ _ ρ _ y s A f v hs hv hf hw B U S hb hsub V _ _ W _ _ _ _ _ h F
    H hF _ z u hu he σ J D
  have hσ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hn : NeZero (ρ B) := ⟨(measure_ball_pos ρ y hs).ne'⟩
  obtain ⟨T, hT, hc, hp, hi, hbound, ht⟩ :=
    native_metric_trace ρ y s A f v hs hv hf hw hb hsub h F hF
  have hch := native_trace_chord h F z u T S hc
    (fun x hx => ⟨(hF x hx).1, he x hx, hbound x hx⟩)
  have hpos : ∀ᵐ x ∂σ, 0 ≤ T x := ae_of_all _ hp
  have hlen : ∀ p q : E, (∀ t ∈ Icc (0 : ℝ) 1,
      p + (t : ℂ) • (q - p) ∈ B ∧ f (p + (t : ℂ) • (q - p)) ≠ 0) →
      (u q - u p) ^ 2 ≤ 4 * s ^ 2 * ∫ t in Icc (0 : ℝ) 1, T (p + (t : ℂ) • (q - p)) := by
    intro p q hreg
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • (q - p) ∈ S := hreg
    have h₁ : p ∈ S := by simpa using hseg 0 (left_mem_Icc.mpr zero_le_one)
    have h₂ : q ∈ S := by simpa [add_comm p] using hseg 1 (right_mem_Icc.mpr zero_le_one)
    have hd : ‖q - p‖ ≤ 2 * s := by
      rw [← dist_eq_norm]
      linarith only [dist_triangle_right q p y, mem_ball.mp h₁.1, mem_ball.mp h₂.1]
    refine (hch p q hseg).trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => hp _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq (by ring)
  obtain ⟨hj, hk⟩ := native_integrated_chords ρ y s f hf hw u T (4 * s ^ 2)
    hu hT (by positivity) hpos hi hlen
  refine ⟨integrable_of_pair_sq u hu hj, hj, hk.trans ?_, ?_⟩
  · change 4 * s ^ 2 * (J * ρ.real B) * (∫ x, T x ∂σ) ≤ _
    rw [show 4 * s ^ 2 * (J * ρ.real B) * (∫ x, T x ∂σ) =
      4 * (J * ρ.real B) * (s ^ 2 * ∫ x, T x ∂σ) by ring]
    exact mul_le_mul_of_nonneg_left ht (by unfold J; positivity)
  intro K t π _ hK hk' ht' hπ ha P
  obtain ⟨hp', hi'⟩ := native_chart_approximation ρ y s f hf hw K t π hK hk' ht' hπ ha
    u T 1 hu hT zero_le_one hpos hi (by
      intro p q hreg
      rw [one_mul]
      exact hch p q hreg)
  rw [one_mul] at hi'
  refine ⟨hp', hi'.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
  rw [le_div_iff₀ (by positivity : 0 < s ^ 2), mul_comm]
  exact ht

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_potential_smoothing))

end DifferentialGeometry.PDE.RicciFlow
end
