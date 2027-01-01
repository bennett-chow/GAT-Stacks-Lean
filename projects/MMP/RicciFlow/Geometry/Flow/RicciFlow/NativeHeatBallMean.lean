/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenReference
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntrinsicHeat
import RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets

/-! # From proper Sobolev and heat gradient estimates to a ball mean bound -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- The constant precedes all slabs, clocks, logarithmic costs and tests. -/
def nativeHeatBallMeanContract (q C : ℝ) : Prop :=
  1 < q → 0 < C → ∃ c : ℝ, 0 < c ∧
  ∀ {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D) (t b : ℝ),
    let g := S.family.metric t
    let μ := riemannianVolumeMeasure II M g
    t < b → slabLogLaplacian S t (b - t) → IsFiniteMeasure μ →
    nativeSupportAll g (1 - 1 / q) C →
    ∀ (τ θ B : ℝ) (u : C^∞⟮II, M; ℝ⟯), 0 < τ → 0 < θ → θ * Real.sqrt τ ≤ 1 → 0 ≤ B →
      (∀ x, 0 ≤ u x) → (∀ x, τ * normGradSqFun g u x ≤ B ^ 2 - u x ^ 2) →
      ∀ x, c * (θ * Real.sqrt τ) ^ (2 * (q / (q - 1))) * (u x - θ * B) ≤ ∫ y, u y ∂μ

open UniformSpace DifferentialGeometry.Analysis.ConvexLogCutoff
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost gradient_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation

omit [PreconnectedSpace M] in
private lemma mean_cutoffs {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D)
    {t b : ℝ} (ht : t < b) (h : slabLogLaplacian S t (b - t)) :
    let g := S.family.metric t
    let μ := riemannianVolumeMeasure II M g
    ∃ χ : ℕ → C^∞⟮II, M; ℝ⟯, (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i x, χ i x ∈ Icc 0 1) ∧ (∀ x, Tendsto (fun i => χ i x) atTop (𝓝 1)) ∧
      Tendsto (fun i => ∫ x, normGradSqFun g (χ i) x ∂μ) atTop (𝓝 0) := by
  intro g μ
  obtain ⟨L, K, hl, hp, hΔ⟩ := h
  have h0 := hΔ 0 (left_mem_Icc.mpr (sub_nonneg.mpr ht.le))
  rw [add_zero] at h0
  have hs := logCut_support L hp
  have hb (j : ℕ) (x : M) : logCut L j x ∈ Icc (0 : ℝ) 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hl x)))
  refine ⟨logCut L, hs, hb, fun x => tendsto_cutoff (-L x), ?_⟩
  have hv : Tendsto (fun j : ℕ => 2 * K / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun j => integral_nonneg (normGradSqFun_nonneg g (logCut L j)))
    (fun j => ?_) hv
  obtain ⟨hi, hu⟩ := lap_cost g L j (hs j) K h0
  exact (gradient_cost g _ (hs j) (hb j) hi).2.trans hu

private lemma mean_lower {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] {U : Set Y} (hu : MeasurableSet U) {v : Y → ℝ}
    (hi : Integrable v μ) (hp : ∀ y, 0 ≤ v y) {c b : ℝ} (hc : 0 ≤ c)
    (hm : ENNReal.ofReal c ≤ μ U) (hb : ∀ y ∈ U, b ≤ v y) :
    c * b ≤ ∫ y, v y ∂μ := by
  rcases le_total b 0 with hn | hn
  · exact (mul_nonpos_of_nonneg_of_nonpos hc hn).trans (integral_nonneg hp)
  have hμ : c ≤ μ.real U := by
    simpa only [ENNReal.toReal_ofReal hc, measureReal_def] using
      ENNReal.toReal_mono (measure_ne_top μ U) hm
  refine (mul_le_mul_of_nonneg_right hμ hn).trans ?_
  rw [← smul_eq_mul, ← setIntegral_const]
  exact (setIntegral_mono_on (integrable_const b).integrableOn hi.integrableOn hu hb).trans
    (setIntegral_le_integral hi (ae_of_all _ hp))

omit [PreconnectedSpace M] [SigmaCompactSpace M] [T2Space M] in
private lemma mean_oscillation (g : SmoothRiemannianMetric II M)
    {τ θ B : ℝ} {u : C^∞⟮II, M; ℝ⟯} (hτ : 0 < τ) (hθ : 0 < θ) (hb : 0 ≤ B)
    (hd : ∀ x, τ * normGradSqFun g u x ≤ B ^ 2 - u x ^ 2)
    (x y : M) (hy : riemannianEDistOf g x y ≤ ENNReal.ofReal (θ * Real.sqrt τ)) :
    u x - θ * B ≤ u y := by
  have he := native_intrinsic_heat g (τ / 2) B (half_pos hτ) hb u (fun _ => B ^ 2)
    (u.contMDiff.of_le (by simp)) (fun z => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hd z)
    (fun _ => le_rfl) x y _ (by positivity) hy
  rw [mul_div_cancel₀ _ two_ne_zero] at he
  have hk : B / Real.sqrt τ * (θ * Real.sqrt τ) = θ * B := by
    field_simp
  rw [hk] at he
  linarith only [(abs_le.mp he).2]

/-- On every proper slice the cost of the logarithmic cutoff vanishes
before the uniform Sobolev and ball-volume constants are used. -/
theorem native_heat_ball_mean (q C : ℝ) :
    nativeHeatBallMeanContract (E := E) (M := M) q C := by
  intro hq hC
  obtain ⟨A, ha, hsob⟩ := native_core_sobolev (E := E) (M := M) q C hq hC
  let c := (5 * A) ^ (-(q / (q - 1))) * (2 : ℝ) ^ (-(2 * q / (q - 1) ^ 2))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro D S t b g μ ht hl hμ hs τ θ B u hτ hθ hr hb hp hd x
  obtain ⟨χ, hχ, hχb, hχt, hχe⟩ := mean_cutoffs S ht hl
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MeasurableSpace (Completion M) := borel _
  let : BorelSpace (Completion M) := ⟨rfl⟩
  obtain ⟨_, _, hball⟩ := Geometry.Measure.compact_intrinsic_completion_of_ae_core_sobolev
    g ha hq (fun i y => χ i y) (fun i => ⟨(χ i).contMDiff, hχ i⟩) hχb
    (ae_of_all _ hχt) hχe (hsob g hs)
  have hm := hball x (θ * Real.sqrt τ) (by positivity) hr
  rw [Measure.map_apply (Completion.continuous_coe M).measurable Metric.isOpen_eball.measurableSet,
    show 2 * q / (q - 1) = 2 * (q / (q - 1)) by ring] at hm
  have hi : Integrable (⇑u) μ := by
    apply (integrable_const (μ := μ) B).mono' u.contMDiff.continuous.aestronglyMeasurable
    filter_upwards [] with y
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by
      linarith only [hd y, mul_nonneg hτ.le (normGradSqFun_nonneg g u y)]) hb)
  refine mean_lower μ (Metric.isOpen_eball.measurableSet.preimage
    (Completion.continuous_coe M).measurable) hi hp (by positivity) hm ?_
  intro y hy
  change edist (y : Completion M) (x : Completion M) < _ at hy
  rw [edist_comm, Completion.edist_eq, g.toPseudoMetricSpace_edist] at hy
  exact mean_oscillation g hτ hθ hb hd x y hy.le

end DifferentialGeometry.PDE.RicciFlow
end
