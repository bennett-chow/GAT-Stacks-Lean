/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSliceHessian
import OriginalPullbackTraceSources

/-! # Integrated metric trace on the regular locus -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Bundle Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Use the real orthonormal trace of the given pullback metric.
The submeans hold on the intermediate ball, including deleted
centers. Only regular points need a metric identity. -/
def nativeMetricTraceContract : Prop :=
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
      (h : SmoothRiemannianMetric 𝓘(ℝ, V) W) (F : E → W),
      let H := fun x d =>
        let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x d
        h.inner (F x) Y Y
      (∀ x ∈ S, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F x ∧ ContDiffAt ℝ 2 v x ∧
        ∀ d : E, let Q := fderiv ℝ (fderiv ℝ v) x
                 H x d = (Q d d + Q (Complex.I • d) (Complex.I • d)) / 2) →
      ∃ T : E → ℝ, Measurable T ∧ ContinuousOn T S ∧ (∀ x, 0 ≤ T x) ∧
        IntegrableOn T B ρ ∧ (∀ x ∈ S, ∀ d, H x d ≤ ‖d‖ ^ 2 * T x) ∧
        s ^ 2 * (∫ x in B, T x ∂ρ) ≤
          2 * (Module.finrank ℝ E : ℝ) * ∫ x in U, |v x - A| ∂ρ

open Metric

private theorem slice_mean_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : E → ℝ} {x : E} (d : E) (hv : ContDiffAt ℝ 2 v x) (a : ℝ)
    (ha : let Q := fderiv ℝ (fderiv ℝ v) x
          a = (Q d d + Q (Complex.I • d) (Complex.I • d)) / 2) :
    Tendsto (fun r => Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r / r ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (a / 2)) := by
  obtain ⟨hc, hh⟩ := native_slice_hessian v x d hv
  have ht := native_circle_hessian _ hc
  dsimp only at ht ha
  rw [hh, hh, one_smul, zero_smul, add_zero] at ht
  rw [ha, div_div]
  norm_num
  exact ht

/-- An analytic separator transfers the smooth identity almost
everywhere on the inner ball. Sum only after deriving integrability
of each real squared velocity. -/
theorem native_metric_trace : nativeMetricTraceContract := by
  intro E _ _ _ _ _ ρ _ y s A f v hs hv hf hw B U S hb hsub V _ _ W _ _ _ h F H hF
  have hS : IsOpen S :=
    (hf.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      isClosed_singleton.isOpen_compl
  let μ := ρ.restrict B
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hn : NeZero (ρ B) := ⟨(measure_ball_pos ρ y hs).ne'⟩
  have ha : ∀ᵐ x ∂μ, x ∈ S := by
    have hreg := Measure.ae_ae_of_ae_prod (native_ae_regular_chords ρ y s f hf hw)
    filter_upwards [hreg] with x hx
    obtain ⟨z, hz⟩ := hx.exists
    simpa [S, B] using hz 0 (left_mem_Icc.mpr zero_le_one)
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let b := stdOrthonormalBasis ℝ E
  let L := fun i => S.indicator (fun x => H x (b i))
  let T := fun x => ∑ i, L i x
  obtain ⟨hl, hm, hc, hp, hbound⟩ := native_regular_trace b h F S hS
    (fun x hx => (hF x hx).1)
  let I := ∫ x in U, |v x - A| ∂ρ
  have ht (i) : Integrable (L i) μ ∧ s ^ 2 * (∫ x, L i x ∂μ) ≤ 2 * I := by
    have hbi := b.norm_eq_one i
    have hi := native_circle_trace ρ y (b i) s A v (fun x => L i x / 2) hs hv
      ((hl i).1.div_const _) hb (hsub _ hbi)
    have hlim : ∀ᵐ x ∂μ,
        Tendsto (fun r => Real.circleAverage (fun z : ℂ => v (x + z • b i) - v x) 0 r / r ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (L i x / 2)) := by
      filter_upwards [ha] with x hx
      unfold L
      rw [indicator_of_mem hx]
      exact slice_mean_limit (b i) (hF x hx).2.1 _ ((hF x hx).2.2 _)
    obtain ⟨hint, _, hle⟩ := hi hlim
    have hj : Integrable (fun x => L i x / 2) μ := hint
    refine ⟨?_, ?_⟩
    · simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hj.mul_const 2
    · rw [integral_div, hbi, one_pow, one_mul] at hle
      change s ^ 2 * ((∫ x, L i x ∂μ) / 2) ≤ I at hle
      linarith only [hle]
  have hi := fun i => (ht i).1
  refine ⟨T, hm, hc, hp, integrable_finsetSum _ (fun i _ => hi i), hbound, ?_⟩
  change s ^ 2 * (∫ x, ∑ i, L i x ∂μ) ≤ 2 * (Module.finrank ℝ E : ℝ) * I
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => (ht i).2)).trans_eq ?_
  simp [mul_left_comm, mul_assoc]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_metric_trace))

end DifferentialGeometry.PDE.RicciFlow
end
