/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRadialTrace
import OriginalDiscGradientSources

/-! # Logarithmic scale comparison for the distance mean -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Real logarithmic derivatives of the same observables against
one rotation invariant law. The derivatives are taken at a
prescribed clock, with a local complex smoothing neighborhood. -/
def nativeMetricScaleContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (y : E) (s : ℝ) (f : E → ℂ) (v : E → ℝ),
    let B := Metric.ball y s
    let S := {x | x ∈ B ∧ f x ≠ 0}
    AnalyticOnNhd ℂ f (Metric.closedBall y s) → Measurable v →
    (∃ C : ℝ, ∀ x ∈ B, |v x| ≤ C) →
    (∀ x d : E, ∀ r : ℝ, 0 < r → (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • d ∈ B) →
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r) →
    ∀ (μ : Measure E) [IsProbabilityMeasure μ] (x : E) (τ R : ℝ), 0 < R →
      (∀ a : ℂ, ‖a‖ = 1 → MeasurePreserving (fun w : E => a • w) μ μ) →
      let D := Metric.ball (0 : ℂ) R
      let d := fun w : E => (Real.exp τ : ℂ) • w
      let p := fun w => x + d w
      let A := fun (b : ℂ) w => p w + b • d w
      (∀ᵐ w ∂μ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, A z w ∈ B) →
      (∀ b ∈ D, ∀ᵐ w ∂μ, f (A b w) ≠ 0) →
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
        {W : Type*} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
        [RegularSpace W] [PreconnectedSpace W] (h : SmoothRiemannianMetric 𝓘(ℝ, V) W)
        (F : E → W),
        let H := fun x e =>
          let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x e
          h.inner (F x) Y Y
        (∀ x ∈ S, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F x ∧ ContDiffAt ℝ 2 v x ∧
          ∀ e : E, let Q := fderiv ℝ (fderiv ℝ v) x
                   H x e = (Q e e + Q (Complex.I • e) (Complex.I • e)) / 2) →
        let : PseudoMetricSpace W := h.toPseudoMetricSpace
        ∀ (z : Completion W) (u : E → ℝ),
          (∀ x ∈ S, u x = dist z (F x : Completion W)) →
          let U := fun b => ∫ w, u (A b w) ∂μ
          let P := fun b => ∫ w, v (A b w) ∂μ
          (∀ b ∈ D, Integrable (fun w => u (A b w)) μ) → ContinuousOn U D →
          DifferentiableAt ℝ U 0 → ContDiffAt ℝ 2 P 0 →
          let a := fun t : ℝ => ∫ w, u (x + Real.exp t • w) ∂μ
          let b := fun t : ℝ => ∫ w, v (x + Real.exp t • w) ∂μ
          HasDerivAt a (deriv a τ) τ ∧ HasDerivAt b (deriv b τ) τ ∧
          HasDerivAt (deriv b) (deriv (deriv b) τ) τ ∧
          2 * deriv a τ ^ 2 ≤ deriv (deriv b) τ

open Complex

/-- The multiplier of the sample is exp(τ) times the new
complex scale. Rotate the law for the potential, then use
the same radial clock for the potential and the distance. -/
theorem native_metric_scale : nativeMetricScaleContract := by
  intro E _ _ _ _ _ y s f v B S hf hv hbd hc μ _ x τ R hR hr D d p A hA ha
    V _ _ W _ _ _ _ _ h F H hF _ z u hu U P hi hU hdu hP a b
  have hd : Measurable d := by unfold d; fun_prop
  have hp : Measurable p := by unfold p; fun_prop
  have hg := (native_metric_gradient y s f v hf hv hbd hc μ p d R hp hd hR hA ha
    h F hF z u hu hi hU hdu hP).1 1
  rw [norm_one, one_pow, one_mul] at hg
  have hm (c : ℂ) (w : E) : A (c - 1) w = x + (c * (Real.exp τ : ℂ)) • w := by
    simp only [A, p, d, sub_smul, one_smul, mul_smul, add_assoc]
    abel
  have hrot (t : ℝ) : P (exp (t * I) - 1) = P 0 := by
    let c := exp (t * I)
    have he (w : E) : A (c - 1) w = A 0 (c • w) := by
      rw [hm, mul_comm c, mul_smul]
      simp [A, p, d]
    have hm' : Measurable (fun w => v (A 0 w)) := by unfold A; fun_prop
    have hpres := hr c (norm_exp_ofReal_mul_I t)
    change (∫ w, v (A (c - 1) w) ∂μ) = ∫ w, v (A 0 w) ∂μ
    simp only [he]
    exact (integral_map hpres.measurable.aemeasurable hm'.aestronglyMeasurable).symm.trans
      (by rw [hpres.map_eq])
  let k := fun t : ℝ => (Real.exp (t - τ) : ℂ) - 1
  have he (t : ℝ) (w : E) : A (k t) w = x + Real.exp t • w := by
    unfold k
    rw [hm, ← ofReal_mul, ← Real.exp_add, sub_add_cancel]
    rfl
  have he₁ : a = U ∘ k := by ext t; simp only [a, Function.comp_apply, U, he]
  have he₂ : b = fun t => P (k t) := by ext t; simp only [b, P, he]
  have hk : HasDerivAt k 1 τ := by
    simpa [k] using ((((hasDerivAt_id' τ).sub_const τ).exp.ofReal_comp).sub_const (1 : ℂ))
  have hda : HasDerivAt a (fderiv ℝ U 0 1) τ := by
    rw [he₁]
    exact hdu.hasFDerivAt.comp_hasDerivAt_of_eq τ hk (by simp [k])
  obtain ⟨hb, hbb⟩ := native_radial_trace P τ hP hrot
  rw [he₂, hda.deriv, hb.deriv, hbb.deriv]
  refine ⟨hda, hb, hbb, ?_⟩
  linarith only [hg]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_metric_scale))

end DifferentialGeometry.PDE.RicciFlow
end
