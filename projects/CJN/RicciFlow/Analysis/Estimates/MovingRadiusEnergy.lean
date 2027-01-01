/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RicciAnnularEnergy
import RicciFlow.MeasureTheory.Integral.NestedAverageDifference

/-! Control of moving ball radii and their volume normalizations for actual
Riemannian gradient energies.  Varying-space energy convergence remains a premise. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem abs_normGradSq_ball_average_sub_le_of_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {q r R L : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o R))
    (hgrad : ∀ x ∈ riemannianBallOf g o R, normGradSqFun g f x ≤ L ^ 2) :
    |(∫ x, normGradSqFun g f x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) -
      ∫ x, normGradSqFun g f x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]| ≤
        L ^ 2 * (1 - hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) := by
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let B := riemannianBallOf g o r
  have hR : 0 < R := hr.trans_le hrR
  have hΩ : IsOpen Ω := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hsub : B ⊆ Ω := riemannianBallOf_mono g o hrR
  have hm := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hmB := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hFi : IntegrableOn (normGradSqFun g f) Ω μ :=
    IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hm.2)
      ((contMDiffOn_inner_gradFun g hΩ hf hf).continuousOn.aestronglyMeasurable hΩ.measurableSet)
      (L ^ 2) ((ae_restrict_mem hΩ.measurableSet).mono (fun x hx => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (normGradSqFun_nonneg g f x)] using hgrad x hx))
  have hb := ProbabilityTheory.abs_integral_cond_sub_le_of_nonneg_bounded
    hB.measurableSet hΩ.measurableSet hsub hmB.1 hm.2 hFi
    (fun x _ => normGradSqFun_nonneg g f x) hgrad
  let : IsProbabilityMeasure μ[|Ω] := isProbabilityMeasure_cond_riemannianBall g hg o hR
  have hmass := cond_riemannianBall_concentric_lower_bound_of_local_ricci
    g hg o hq hr hrR hRic
  have hratio0 : 0 ≤ hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R :=
    (div_pos (hyperbolicRadialVolume_pos hq hr) (hyperbolicRadialVolume_pos hq hR)).le
  have hmassReal : hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R ≤ μ.real B / μ.real Ω := by
    have hc := ENNReal.toReal_mono (measure_ne_top (μ[|Ω]) B) hmass
    rw [ProbabilityTheory.cond_apply hΩ.measurableSet, inter_eq_right.mpr hsub,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hratio0] at hc
    simpa only [Measure.real, div_eq_mul_inv, mul_comm] using hc
  exact hb.trans (mul_le_mul_of_nonneg_left (by linarith only [hmassReal]) (sq_nonneg L))

/-- The change in the actual normalized Dirichlet energy between two concentric
balls is controlled by the sharp Bishop–Gromov model-volume ratio. -/
theorem abs_normGradSq_ball_average_sub_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {q r s R L : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hs : 0 < s) (hrR : r ≤ R) (hsR : s ≤ R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o R))
    (hgrad : ∀ x ∈ riemannianBallOf g o R, normGradSqFun g f x ≤ L ^ 2) :
    |(∫ x, normGradSqFun g f x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) -
      ∫ x, normGradSqFun g f x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o s]| ≤
        L ^ 2 * (1 - hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (min r s) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (max r s)) := by
  rcases le_total r s with hrs | hsr
  · have hsub := riemannianBallOf_mono g o hsR
    have hb := abs_normGradSq_ball_average_sub_le_of_le g hg o hq hr hrs
      (fun x hx => hRic x (hsub hx)) (hf.mono hsub) (fun x hx => hgrad x (hsub hx))
    simpa only [min_eq_left hrs, max_eq_right hrs] using hb
  · have hsub := riemannianBallOf_mono g o hrR
    have hb := abs_normGradSq_ball_average_sub_le_of_le g hg o hq hs hsr
      (fun x hx => hRic x (hsub hx)) (hf.mono hsub) (fun x hx => hgrad x (hsub hx))
    simpa only [min_eq_right hsr, max_eq_left hsr, abs_sub_comm] using hb

/-- Conditional ball energies are uniformly continuous in radius across a family
of complete manifolds with a common lower Ricci bound and bounded gradients on a
larger observation ball.  No convergence of the manifolds or functions is assumed. -/
theorem tendstoUniformly_normGradSq_ball_average
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, N i)
    {q R A L : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hRA : R < A)
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) A)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f : ∀ i, N i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) A))
    (hgrad : ∀ i x, x ∈ riemannianBallOf (g i) (o i) A →
      normGradSqFun (g i) (f i) x ≤ L ^ 2) :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    TendstoUniformly (fun r i => ∫ x, normGradSqFun (g i) (f i) x
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) r])
      (fun i => ∫ x, normGradSqFun (g i) (f i) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) (𝓝 R) := by
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  have hV : 0 < V R := hyperbolicRadialVolume_pos hq hR
  have hVc : Continuous V := continuous_iff_continuousAt.mpr (fun r =>
    ((hyperbolicSn_continuous q).pow (Module.finrank ℝ E - 1)).integral_hasStrictDerivAt
      0 r |>.hasDerivAt.continuousAt)
  have hlim : Tendsto (fun r => L ^ 2 * (1 - V (min r R) / V (max r R))) (𝓝 R) (𝓝 0) := by
    have hc : ContinuousAt (fun r => L ^ 2 * (1 - V (min r R) / V (max r R))) R :=
      (continuousAt_const.sub
        ((hVc.comp (continuous_id.min continuous_const)).continuousAt.div
          (hVc.comp (continuous_id.max continuous_const)).continuousAt
          (by simpa only [Function.comp_apply, id_eq, max_self] using hV.ne'))).const_mul (L ^ 2)
    simpa only [min_self, max_self, div_self hV.ne', sub_self, mul_zero] using hc.tendsto
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Ioi_mem_nhds hR, Iio_mem_nhds hRA,
    hlim.eventually (Iio_mem_nhds hε)] with r hr hrA hb
  intro i
  have hbound := abs_normGradSq_ball_average_sub_le (g i) (hg i) (o i)
    hq hr hR hrA.le hRA.le (hRic i) (hf i) (hgrad i)
  simpa only [Real.dist_eq, abs_sub_comm] using hbound.trans_lt hb

/-- Converging radii preserve a known energy limit on the fixed radius.  The fixed-radius
energy convergence is an explicit premise; this theorem only controls the varying domains
and their probability normalizations. -/
theorem tendsto_normGradSq_ball_average_of_tendsto_radius
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, N i)
    {q R A L : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hRA : R < A)
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) A)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f : ∀ i, N i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) A))
    (hgrad : ∀ i x, x ∈ riemannianBallOf (g i) (o i) A →
      normGradSqFun (g i) (f i) x ≤ L ^ 2)
    {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l (𝓝 R)) {a : ℝ} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => ∫ x, normGradSqFun (g i) (f i) x
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 a) →
    Tendsto (fun i => ∫ x, normGradSqFun (g i) (f i) x
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) (r i)]) l (𝓝 a) := by
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hfixed
  have hu := tendstoUniformly_normGradSq_ball_average N g hg o hq hR hRA hRic f hf hgrad
  have hd : Tendsto (fun i =>
      (∫ x, normGradSqFun (g i) (f i) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) (r i)]) -
      ∫ x, normGradSqFun (g i) (f i) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hr.eventually (Metric.tendstoUniformly_iff.mp hu ε hε)] with i hi
    simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using hi i
  simpa only [sub_add_cancel, zero_add] using hd.add hfixed

end RicciFlow.Analysis.Estimates
