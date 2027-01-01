/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScaleChords
import OriginalChartOverlapSources

/-! # The squared chart error at the smoothing scale -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Estimate the translation average at one scale. The kernel
law need only be absolutely continuous on the unit ball. The
constant is independent of the scale and the kernel density. -/
def nativeChartApproximationContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (y : E) (r : ℝ) (f : E → ℂ), AnalyticOnNhd ℂ f (Metric.closedBall y r) →
    (∃ p ∈ Metric.ball y r, f p ≠ 0) →
    ∀ (K : Set E) (s : ℝ) (π : Measure E) [IsProbabilityMeasure π],
      let B := Metric.ball y r
      MeasurableSet K → K ⊆ B → 0 < s → π ≪ ρ →
      (∀ᵐ w ∂π, ‖w‖ ≤ 1 ∧ ∀ p ∈ K, p + s • w ∈ B) →
      ∀ (u T : E → ℝ) (C : ℝ), Measurable u → Measurable T → 0 ≤ C →
        (∀ᵐ x ∂ρ.restrict B, 0 ≤ T x) → IntegrableOn T B ρ →
        (∀ p q : E, (∀ t ∈ Icc (0 : ℝ) 1,
            p + (t : ℂ) • (q - p) ∈ B ∧ f (p + (t : ℂ) • (q - p)) ≠ 0) →
          (u q - u p) ^ 2 ≤ C * ‖q - p‖ ^ 2 *
            ∫ t in Icc (0 : ℝ) 1, T (p + (t : ℂ) • (q - p))) →
        let U := fun p => ∫ w, u (p + s • w) ∂π
        IntegrableOn (fun p => (u p - U p) ^ 2) K ρ ∧
        (∫ p in K, (u p - U p) ^ 2 ∂ρ) ≤ C * s ^ 2 * ∫ z in B, T z ∂ρ

private theorem chart_sample_square {X : Type*} [MeasurableSpace X]
    {π : Measure X} [IsProbabilityMeasure π] (a : ℝ) {v : X → ℝ} (hv : Measurable v)
    (hi : Integrable (fun w => (v w - a) ^ 2) π) :
    (a - ∫ w, v w ∂π) ^ 2 ≤ ∫ w, (v w - a) ^ 2 ∂π := by
  have ht : Integrable (fun w => v w - a) π :=
    ((memLp_two_iff_integrable_sq (hv.sub measurable_const).aestronglyMeasurable).mpr hi).integrable
      (by norm_num)
  have hv' : Integrable v π := by
    refine (ht.add (integrable_const a)).congr (ae_of_all _ fun w => ?_)
    exact sub_add_cancel (v w) a
  have hc : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
  have hj := hc.map_integral_le (by fun_prop) isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) ht hi
  rw [integral_sub hv' (integrable_const a)] at hj
  rw [sub_sq_comm]
  simpa using hj

private theorem chart_sample_error {X : Type*} [MeasurableSpace X]
    {μ π : Measure X} [SFinite μ] [IsProbabilityMeasure π] (u : X → ℝ) (v : X × X → ℝ)
    (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun a => (v a - u a.1) ^ 2) (μ.prod π)) :
    let U := fun p => ∫ w, v (p, w) ∂π
    Integrable (fun p => (u p - U p) ^ 2) μ ∧
    (∫ p, (u p - U p) ^ 2 ∂μ) ≤ ∫ a, (v a - u a.1) ^ 2 ∂μ.prod π := by
  intro U
  have hm : Measurable U := hv.stronglyMeasurable.integral_prod_right'.measurable
  have he : ∀ᵐ p ∂μ, (u p - U p) ^ 2 ≤ ∫ w, (v (p, w) - u p) ^ 2 ∂π :=
    hi.prod_right_ae.mono fun p hp =>
      chart_sample_square (u p) (hv.comp measurable_prodMk_left) hp
  have ha : Integrable (fun p => (u p - U p) ^ 2) μ := by
    refine hi.integral_prod_left.mono' (by fun_prop) ?_
    filter_upwards [he] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hp
  rw [integral_prod _ hi]
  exact ⟨ha, integral_mono_ae ha hi.integral_prod_left he⟩

/-- Transfer regularity at one fixed positive scale. The estimate
itself uses translations and keeps the squared scale untouched. -/
theorem native_chart_approximation : nativeChartApproximationContract := by
  intro E _ _ _ _ _ ρ _ y r f hf hw K s π _ B hK hk hs hπ ha u T C hu hT hC ht hi hlen U
  let μ := ρ.restrict K
  let ν := ρ.restrict B
  let τ := volume.restrict (Icc (0 : ℝ) 1)
  let F := fun a : E × E => (a.1, a.1 + s • a.2)
  let g := fun a : (E × E) × ℝ => a.1.1 + a.2 • (s • a.1.2)
  let v := fun a : E × E => u (a.1 + s • a.2)
  let D := fun a : E × E => (v a - u a.1) ^ 2
  have hμ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top measure_ball_ne_top (measure_mono hk))
  have hτ : IsFiniteMeasure τ := by unfold τ; infer_instance
  have hF : Measurable F := by unfold F; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hv : Measurable v := by unfold v; fun_prop
  obtain ⟨hnull, hdom⟩ := native_scale_chords ρ K B s π hK Metric.isOpen_ball.measurableSet
    (convex_ball _ _) measure_ball_ne_top hk hs hπ (ha.mono fun _ hw' => hw'.2)
  have hreg := ae_of_ae_map (μ := μ.prod π) hF.aemeasurable
    ((native_ae_regular_chords ρ y r f hf hw).filter_mono hnull.ae_le)
  change Integrable T ν at hi
  have hint : Integrable (fun a => T (g a)) ((μ.prod π).prod τ) :=
    (hi.mono_measure hdom).comp_measurable hg
  have hpos : ∀ᵐ a ∂(μ.prod π).prod τ, 0 ≤ T (g a) :=
    ae_of_ae_map hg.aemeasurable (ht.filter_mono (ae_mono hdom))
  have hsum : (∫ a, T (g a) ∂(μ.prod π).prod τ) ≤ ∫ x, T x ∂ν := by
    rw [← integral_map hg.aemeasurable hT.aestronglyMeasurable]
    exact integral_mono_measure hdom ht hi
  have hle : ∀ᵐ a ∂μ.prod π, D a ≤ C * s ^ 2 * ∫ t, T (g (a, t)) ∂τ := by
    filter_upwards [hreg, Measure.quasiMeasurePreserving_snd.ae ha,
      Measure.ae_ae_of_ae_prod hpos] with a hgood hnorm hnonneg
    have h := hlen a.1 (a.1 + s • a.2) hgood
    rw [add_sub_cancel_left] at h
    have hn : ‖s • a.2‖ ≤ s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      exact mul_le_of_le_one_right hs.le hnorm.1
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) hC)
      (integral_nonneg_of_ae hnonneg))
  have hc := hint.integral_prod_left.const_mul (C * s ^ 2)
  have hd : Integrable D (μ.prod π) := by
    have hm : Measurable D := by unfold D; fun_prop
    refine hc.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hle] with a ha'
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ D a from sq_nonneg _)]
    exact ha'
  obtain ⟨hi', hj⟩ := chart_sample_error (μ := μ) (π := π) u v hu hv hd
  refine ⟨hi', hj.trans ((integral_mono_ae hd hc hle).trans ?_)⟩
  rw [integral_const_mul, ← integral_prod _ hint]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_approximation))

end DifferentialGeometry.PDE.RicciFlow
end
