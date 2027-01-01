/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscInputs
import OriginalMarginDiscSources

/-! # Metric chart estimates from one local potential -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

universe uE uV uW

/-- All charts and all completion poles share the same law.
The comparison of the two derivatives also holds in mixed
center and scale directions. -/
def nativeChartEstimates {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace E] (ρ π : Measure E) : Prop :=
  ∀ (y : E) (s A : ℝ) (f : E → ℂ) (v : E → ℝ), 0 < s → Measurable v →
    AnalyticOnNhd ℂ f (Metric.closedBall y s) → (∃ p ∈ Metric.ball y s, f p ≠ 0) →
    let B := Metric.ball y s
    let U := Metric.ball y (2 * s)
    let S := {x | x ∈ B ∧ f x ≠ 0}
    (∃ M : ℝ, ∀ x ∈ U, 0 ≤ A - v x ∧ A - v x ≤ M) →
    (∀ x d : E, ∀ r : ℝ, 0 < r → (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • d ∈ U) →
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r) →
    ∀ {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {W : Type uW} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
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
        let O := {a : E × ℂ | a.2 ≠ 0 ∧ dist a.1 y + ‖a.2‖ < s}
        let D := 2 * (Module.finrank ℝ E : ℝ) * ∫ x in U, |v x - A| ∂ρ
        IntegrableOn u B ρ ∧ IntegrableOn v B ρ ∧
        ContDiffOn ℝ ∞ (fun a : E × ℂ => ∫ w, u (a.1 + a.2 • w) ∂π) O ∧
        ContDiffOn ℝ ∞ (fun a : E × ℂ => ∫ w, v (a.1 + a.2 • w) ∂π) O ∧
        (∀ (K : Set E) (t : ℝ), MeasurableSet K → 0 < t → (∀ p ∈ K, dist p y + t < s) →
          let P := fun p => ∫ w, u (p + t • w) ∂π
          IntegrableOn (fun p => (u p - P p) ^ 2) K ρ ∧
          (∫ p in K, (u p - P p) ^ 2 ∂ρ) ≤ t ^ 2 * (D / s ^ 2)) ∧
        (∀ (x d : E) (c e : ℂ), c ≠ 0 → dist x y + ‖c‖ < s →
          let L := fun (b : ℂ) (w : E) => x + c • w + b • (d + e • w)
          let J := fderiv ℝ (fun b => ∫ w, u (L b w) ∂π) 0
          let Q := fderiv ℝ (fderiv ℝ (fun b => ∫ w, v (L b w) ∂π)) 0
          (J 1) ^ 2 + (J Complex.I) ^ 2 ≤ (Q 1 1 + Q Complex.I Complex.I) / 2) ∧
        ∀ (x : E) (τ : ℝ), dist x y + Real.exp τ < s →
          let a := fun t : ℝ => ∫ w, u (x + Real.exp t • w) ∂π
          let b := fun t : ℝ => ∫ w, v (x + Real.exp t • w) ∂π
          HasDerivAt a (deriv a τ) τ ∧ HasDerivAt b (deriv b τ) τ ∧
          HasDerivAt (deriv b) (deriv (deriv b) τ) τ ∧
          2 * deriv a τ ^ 2 ≤ deriv (deriv b) τ

/-- Choose the common probability from the chart volume alone. -/
def nativeChartEstimatesContract : Prop :=
  ∀ {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ],
    ∃ (π : Measure E) (C : ℝ), nativeDiscLaw ρ π C ∧ nativeChartEstimates.{uE, uV, uW} ρ π

open Metric

private theorem small_circles {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {y : E} {s : ℝ} {v : E → ℝ} (hs : 0 < s)
    (h : ∀ x d : E, ∀ r : ℝ, 0 < r →
      (∀ z ∈ closedBall (0 : ℂ) r, x + z • d ∈ Metric.ball y (2 * s)) →
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r)
    (d : E) (hd : ‖d‖ = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball y (3 * s / 2),
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hs))] with r hr hlt x hx
  apply h x d r hr
  intro z hz
  rw [mem_ball]
  apply lt_of_le_of_lt (dist_triangle _ x _)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one]
  linarith only [mem_closedBall_zero_iff.mp hz, mem_ball.mp hx, show r < s / 2 from hlt]

private theorem moves_inside {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y w : E} {t s : ℝ} (ht : 0 < t) (hw : ‖w‖ ≤ 1) (hx : dist x y + t < s) :
    x + t • w ∈ Metric.ball y s := by
  rw [mem_ball]
  apply lt_of_le_of_lt (dist_triangle _ x _)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, add_comm]
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_of_le_one_right ht.le hw)) hx

/-- Recover integrability from the trace estimate, then take
arbitrary mixed directions and finally the radial choice at the
prescribed scale. The translation bound uses the same law. -/
theorem native_chart_estimates : nativeChartEstimatesContract := by
  intro E _ _ _ _ _ ρ _
  obtain ⟨π, C, hπ⟩ := native_disc_law ρ
  refine ⟨π, C, hπ, ?_⟩
  intro y s A f v hs hv hf hw B U S hb hc V _ _ W _ _ _ _ _ h F H hF _ z u hu he O D
  have hp : IsProbabilityMeasure π := hπ.2.1
  have hBU : B ⊆ U := ball_subset_ball (by linarith)
  have hh (x d : E) (r : ℝ) (hr : 0 < r)
      (hd : ∀ z ∈ closedBall (0 : ℂ) r, x + z • d ∈ B) :
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r :=
    hc x d r hr fun z hz => hBU (hd z hz)
  obtain ⟨hi, _, _, ht⟩ := native_potential_smoothing ρ y s A f v hs hv hf hw hb
    (small_circles hs hc) h F hF z u hu he
  obtain ⟨M, hm⟩ := hb
  have hm' (x) (hx : x ∈ B) : |v x| ≤ |A| + M := by
    obtain ⟨h₁, h₂⟩ := hm x (hBU hx)
    exact abs_le.mpr ⟨by linarith [neg_le_abs A], by linarith [le_abs_self A]⟩
  have hfin : IsFiniteMeasure (ρ.restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hvi : IntegrableOn v B ρ := Integrable.of_bound hv.aestronglyMeasurable (|A| + M)
    ((ae_restrict_mem measurableSet_ball).mono fun x hx =>
      (Real.norm_eq_abs _).trans_le (hm' x hx))
  have hd := native_disc_inputs ρ π C hπ y s f u v hf hw hu hi hv hvi
  have hg := (hπ.2.2.2.2.2.2 y s f hf hw).1
  refine ⟨hi, hvi, hg u hu hi, hg v hv hvi, ?_, ?_, ?_⟩
  · intro K t hK hpos hfit
    have hKB : K ⊆ B := fun x hx => mem_ball.mpr (by linarith only [hfit x hx, hpos])
    apply ht K t π hK hKB hpos hπ.2.2.1
    filter_upwards [hπ.2.2.2.1] with w hw'
    exact ⟨hw'.le, fun p hpk => moves_inside hpos hw'.le (hfit p hpk)⟩
  · intro x d c e h0 hfit
    obtain ⟨R, hR, ha, hr, hj, hU, hdu, hP⟩ := hd x d c e h0 hfit
    exact (native_metric_gradient y s f v hf hv ⟨_, hm'⟩ hh π (fun w => x + c • w)
      (fun w => d + e • w) R (by fun_prop) (by fun_prop) hR ha hr
      h F hF z u he hj hU hdu hP).2
  · intro x τ hfit
    let c : ℂ := Real.exp τ
    have h0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos τ).ne'
    have hfit' : dist x y + ‖c‖ < s := by
      simpa [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos τ)] using hfit
    have hd' := hd x 0 c c h0 hfit'
    simp only [zero_add] at hd'
    obtain ⟨R, hR, ha, hr, hj, hU, hdu, hP⟩ := hd'
    exact native_metric_scale y s f v hf hv ⟨_, hm'⟩ hh π x τ R hR hπ.2.2.2.2.1 ha hr
      h F hF z u he hj hU hdu hP

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_estimates))

end DifferentialGeometry.PDE.RicciFlow
end
