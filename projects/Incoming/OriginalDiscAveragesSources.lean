/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAverages
import OriginalSwapChordsSources

/-! # All pairs for a metric potential on a parameter disc -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Bound all increments of the averaged distance by a local
upper bound on the real Hessian trace of the scalar average
divided by two. The scalar smoothness is on the parameter disc. -/
def nativeMetricDiscContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (y : E) (s : ℝ) (f : E → ℂ) (v : E → ℝ),
    let B := Metric.ball y s
    let S := {x | x ∈ B ∧ f x ≠ 0}
    AnalyticOnNhd ℂ f (Metric.closedBall y s) → Measurable v →
    (∃ C : ℝ, ∀ x ∈ B, |v x| ≤ C) →
    (∀ x d : E, ∀ r : ℝ, 0 < r → (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • d ∈ B) →
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r) →
    ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (p d : X → E) (R : ℝ), Measurable p → Measurable d → 0 < R →
      let D := Metric.ball (0 : ℂ) R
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
        ∀ (z : Completion W) (u : E → ℝ) (M : ℝ),
          (∀ x ∈ S, u x = dist z (F x : Completion W)) →
          let U := fun b => ∫ w, u (A b w) ∂μ
          let P := fun b => ∫ w, v (A b w) ∂μ
          (∀ b ∈ D, Integrable (fun w => u (A b w)) μ) → ContinuousOn U D →
          (∀ b ∈ D, ContDiffAt ℝ 2 P b ∧
            let Q := fderiv ℝ (fderiv ℝ P) b
            (Q 1 1 + Q Complex.I Complex.I) / 2 ≤ M) →
          ∀ a ∈ D, ∀ b ∈ D, (U b - U a) ^ 2 ≤ ‖b - a‖ ^ 2 * M

open Complex Metric

private theorem disc_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) :
    B z z + B (z * I) (z * I) = ‖z‖ ^ 2 * (B 1 1 + B I I) := by
  have he : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  have hi : z * I = (-z.im) • (1 : ℂ) + z.re • I := by
    apply Complex.ext <;> simp
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by linarith only [sq_norm_sub_sq_re z]
  rw [hi, hn]
  conv_lhs => lhs; rw [he]
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem displaced_trace (P : ℂ → ℝ) (b e : ℂ) (M : ℝ)
    (hP : ContDiffAt ℝ 2 P b)
    (hM : let Q := fderiv ℝ (fderiv ℝ P) b
          (Q 1 1 + Q I I) / 2 ≤ M) :
    let G := fun z : ℂ => P (b + z * e)
    let Q := fderiv ℝ (fderiv ℝ G) 0
    ContDiffAt ℝ 2 G 0 ∧ (Q 1 1 + Q I I) / 2 ≤ ‖e‖ ^ 2 * M := by
  obtain ⟨hc, hh⟩ := native_slice_hessian P b e hP
  refine ⟨hc, ?_⟩
  dsimp only at hh hM ⊢
  simp only [smul_eq_mul] at hh
  rw [hh, hh, one_mul, mul_comm I e, disc_trace, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hM (sq_nonneg _)

/-- Average the actual pullback velocities along the displaced
discs. The regular centers may have a different null set at
each fixed parameter. -/
theorem native_metric_disc : nativeMetricDiscContract := by
  intro E _ _ _ _ _ y s f v B S hf hv hbd hc X _ μ _ p d R hp hd hR D A hA ha
    V _ _ W _ _ _ _ _ h F H hF _ z u M hu U P hi hU hP
  have hS : IsOpen S :=
    (hf.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      isClosed_singleton.isOpen_compl
  let L := fun a : E × E => S.indicator (fun x => H x a.2) a.1
  obtain ⟨hm, hn, ht⟩ := native_directional_energy S v hS.measurableSet hv h F
    (fun x hx => (hF x hx).2)
  let G := fun b e w => L (A b w, (e : ℂ) • d w)
  have h0 : ∀ᵐ w ∂μ, f (p w) ≠ 0 := by
    simpa [A] using ha 0 (mem_ball_self hR)
  have hch := native_parameter_chords y s f hf μ p d R hp hd hR (h0.and hA) h F z u
    (fun x hx => ⟨(hF x hx).1, hu x hx⟩)
  refine native_disc_averages μ R M (fun b w => u (A b w)) G hi hU ?_
    (fun _ _ _ => hn _) ?_ hch
  · intro e
    exact hm.comp (show Measurable (fun a : ℂ × X => (A a.1 a.2, e • d a.2)) by
      unfold A
      fun_prop)
  intro b hb e
  let q := A b
  let l := fun w => e • d w
  have hq : Measurable q := by unfold q A; fun_prop
  have hl : Measurable l := by unfold l; fun_prop
  have hreg : ∀ᵐ w ∂μ, q w ∈ S :=
    (hA.and (ha b hb)).mono fun w hw => ⟨hw.1 b (ball_subset_closedBall hb), hw.2⟩
  have he (w : X) (c : ℂ) : q w + c • l w = A (b + c * e) w := by
    simp only [q, A, l, add_smul, mul_smul, add_assoc]
  have hcont : Continuous (fun c : ℂ => b + c * e) := by fun_prop
  have hmem : (fun c : ℂ => b + c * e) ⁻¹' D ∈ 𝓝 0 :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hb))
  obtain ⟨δ, hδ, hδD⟩ := Metric.mem_nhds_iff.mp hmem
  have hline (w : X) (hw : ∀ a ∈ closedBall (0 : ℂ) R, A a w ∈ B)
      (c : ℂ) (hc' : ‖c‖ < δ) : q w + c • l w ∈ B := by
    rw [he]
    exact hw _ (ball_subset_closedBall (hδD (mem_ball_zero_iff.mpr hc')))
  obtain ⟨C, hC⟩ := hbd
  have hbound : ∃ ρ N : ℝ, 0 < ρ ∧ ∀ᵐ w ∂μ, ∀ c : ℂ, ‖c‖ < ρ → |v (q w + c • l w)| ≤ N :=
    ⟨δ, C, hδ, hA.mono fun w hw c hc' => hC _ (hline w hw c hc')⟩
  have hsub : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ w ∂μ,
      0 ≤ Real.circleAverage (fun c : ℂ => v (q w + c • l w) - v (q w)) 0 r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hδ)] with r hr hr'
    filter_upwards [hA] with w hw
    exact hc _ _ r hr (fun c hc' => hline w hw c ((mem_closedBall_zero_iff.mp hc').trans_lt hr'))
  have hdir := ht μ q l hq hl hreg hbound hsub
  have heq : (fun c : ℂ => ∫ w, v (q w + c • l w) ∂μ) = fun c => P (b + c * e) := by
    funext c
    simp only [he, P]
  dsimp only at hdir
  rw [heq] at hdir
  obtain ⟨hcd, hb'⟩ := displaced_trace P b e M (hP b hb).1 (hP b hb).2
  exact ⟨(hdir hcd).1, (hdir hcd).2.trans hb'⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_metric_disc))

end DifferentialGeometry.PDE.RicciFlow
end
