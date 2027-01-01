/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.ConcentricMass
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Uniform boundary energy control from actual lower Ricci and gradient bounds.
Interior energy convergence remains an explicit premise of the full-ball adapter. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace RicciFlow.Analysis.Estimates

private theorem tendsto_integral_ball_left {Z : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) (o : Z) {R : ℝ}
    {e : Z → ℝ} (he : IntegrableOn e (Metric.ball o R) ν) :
    Tendsto (fun r => ∫ z in Metric.ball o r, e z ∂ν) (𝓝[<] R)
      (𝓝 (∫ z in Metric.ball o R, e z ∂ν)) := by
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (μ := ν.restrict (Metric.ball o R)) (l := 𝓝[<] R)
    (F := fun r => (Metric.ball o r).indicator e) (f := e) (fun z => ‖e z‖)
    (Eventually.of_forall fun r => he.aestronglyMeasurable.indicator measurableSet_ball)
    (Eventually.of_forall fun r => Eventually.of_forall fun z => by
      by_cases hz : z ∈ Metric.ball o r
      · simp only [indicator_of_mem hz, le_refl]
      · simp only [indicator_of_notMem hz, norm_zero, norm_nonneg])
    he.norm
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => by
      have hlate : ∀ᶠ r in 𝓝[<] R, dist z o < r :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hz)
      apply tendsto_const_nhds.congr'
      filter_upwards [hlate] with r hr
      exact (indicator_of_mem (show z ∈ Metric.ball o r from hr) e).symm)
  apply hconv.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [integral_indicator measurableSet_ball,
    Measure.restrict_restrict_of_subset (Metric.ball_subset_ball hr.le)]

open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A pointwise gradient bound controls annular energy by the sharp relative
model-volume loss. The measure is normalized on the fixed outer ball, and
integrability of the actual squared gradient is derived from smoothness and its bound. -/
theorem annular_normGradSq_average_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {q r R L : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o R))
    (hgrad : ∀ x ∈ riemannianBallOf g o R, normGradSqFun g f x ≤ L ^ 2) :
    (∫ x in riemannianBallOf g o R \ riemannianBallOf g o r, normGradSqFun g f x
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤
        L ^ 2 * (1 - hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) := by
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let B := riemannianBallOf g o r
  let ν := μ[|Ω]
  have hR : 0 < R := hr.trans_le hrR
  have hΩ : IsOpen Ω := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hsub : B ⊆ Ω := riemannianBallOf_mono g o hrR
  have hm := riemannianBall_volume_ne_zero_ne_top g hg o hR
  let : IsProbabilityMeasure ν := isProbabilityMeasure_cond_riemannianBall g hg o hR
  have hFi : IntegrableOn (normGradSqFun g f) Ω μ :=
    IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hm.2)
      ((contMDiffOn_inner_gradFun g hΩ hf hf).continuousOn.aestronglyMeasurable hΩ.measurableSet)
      (L ^ 2) ((ae_restrict_mem hΩ.measurableSet).mono (fun x hx => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (normGradSqFun_nonneg g f x)] using hgrad x hx))
  have hFν : Integrable (normGradSqFun g f) ν := by
    unfold ν ProbabilityTheory.cond
    exact hFi.smul_measure (by simpa using hm.1)
  have hmass := cond_riemannianBall_concentric_lower_bound_of_local_ricci
    g hg o hq hr hrR hRic
  have hratio0 : 0 ≤ hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R :=
    (div_pos (hyperbolicRadialVolume_pos hq hr) (hyperbolicRadialVolume_pos hq hR)).le
  have hmassReal : hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R ≤ ν.real B := by
    have hb := ENNReal.toReal_mono (measure_ne_top ν B) hmass
    simpa only [ENNReal.toReal_ofReal hratio0, Measure.real] using hb
  have houter : ν.real Ω = 1 := by
    dsimp only [ν, Measure.real]
    rw [ProbabilityTheory.cond_apply_self hm.1 hm.2, ENNReal.toReal_one]
  have hannulus : ν.real (Ω \ B) ≤ 1 - hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R := by
    rw [measureReal_sdiff hsub hB.measurableSet, houter]
    linarith only [hmassReal]
  calc
    _ ≤ L ^ 2 * ν.real (Ω \ B) := by
      have hb := integral_mono_ae hFν.integrableOn (integrable_const (L ^ 2))
        ((ae_restrict_mem (hΩ.measurableSet.diff hB.measurableSet)).mono
          (fun x hx => hgrad x hx.1))
      simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
        mul_comm] using hb
    _ ≤ _ := mul_le_mul_of_nonneg_left hannulus (sq_nonneg L)


/-- Annular energy tends to zero uniformly over a family of complete manifolds
with the same local lower Ricci bound and pointwise gradient bound. Each member
uses its own actual outer-ball conditional volume, with no noncollapse hypothesis. -/
theorem tendstoUniformly_annular_normGradSq_average_zero
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, N i)
    {q R L : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f : ∀ i, N i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) R))
    (hgrad : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R →
      normGradSqFun (g i) (f i) x ≤ L ^ 2) :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    TendstoUniformly (fun r i =>
      ∫ x in riemannianBallOf (g i) (o i) R \ riemannianBallOf (g i) (o i) r,
        normGradSqFun (g i) (f i) x
          ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R])
      (fun _ => 0) (𝓝[<] R) := by
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  have hV : 0 < V R := hyperbolicRadialVolume_pos hq hR
  have hVc : ContinuousAt V R :=
    ((hyperbolicSn_continuous q).pow (Module.finrank ℝ E - 1)).integral_hasStrictDerivAt
      0 R |>.hasDerivAt.continuousAt
  have hlim : Tendsto (fun r => L ^ 2 * (1 - V r / V R)) (𝓝[<] R) (𝓝 0) := by
    have hc : ContinuousAt (fun r => L ^ 2 * (1 - V r / V R)) R :=
      (continuousAt_const.sub (hVc.div_const (V R))).const_mul (L ^ 2)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio R))
    simpa only [div_self hV.ne', sub_self, mul_zero] using ht
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hpos : ∀ᶠ r in 𝓝[<] R, 0 < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hR)
  have hlt : ∀ᶠ r in 𝓝[<] R, r < R := self_mem_nhdsWithin
  filter_upwards [hpos, hlt, hlim.eventually (Iio_mem_nhds hε)] with r hr hrR hb
  intro i
  have hnonneg : 0 ≤ ∫ x in riemannianBallOf (g i) (o i) R \ riemannianBallOf (g i) (o i) r,
      normGradSqFun (g i) (f i) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R] :=
    integral_nonneg (normGradSqFun_nonneg (g i) (f i))
  rw [dist_eq_norm, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact (annular_normGradSq_average_le (g i) (hg i) (o i) hq hr hrR.le (hRic i)
    (hf i) (hgrad i)).trans_lt hb


/-- Convergence of normalized gradient energies on every proper interior ball
extends to the full open ball under a common pointwise gradient bound. The limit
has a specified integrable scalar density; construction of a metric-measure limit
and identification of that density as a singular Sobolev energy are separate inputs. -/
theorem tendsto_normGradSq_average_of_interior_convergence
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, N i)
    {q R L : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f : ∀ i, N i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) R))
    (hgrad : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R →
      normGradSqFun (g i) (f i) x ≤ L ^ 2)
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) (z : Z) {e : Z → ℝ} (he : IntegrableOn e (Metric.ball z R) ν)
    {l : Filter ι} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    (∀ r, 0 < r → r < R →
      Tendsto (fun i => ∫ x in riemannianBallOf (g i) (o i) r, normGradSqFun (g i) (f i) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l
        (𝓝 (∫ y in Metric.ball z r, e y ∂ν))) →
    Tendsto (fun i => ∫ x, normGradSqFun (g i) (f i) x
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l
      (𝓝 (∫ y in Metric.ball z R, e y ∂ν)) := by
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hinterior
  let μ (i : ι) := riemannianVolumeMeasure I (N i) (g i)
  let Ω (i : ι) := riemannianBallOf (g i) (o i) R
  let P (i : ι) := (μ i)[|Ω i]
  have hΩ (i : ι) : IsOpen (Ω i) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hFi (i : ι) : Integrable (normGradSqFun (g i) (f i)) (P i) := by
    have hm := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hR
    have hi : IntegrableOn (normGradSqFun (g i) (f i)) (Ω i) (μ i) :=
      IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hm.2)
        ((contMDiffOn_inner_gradFun (g i) (hΩ i) (hf i) (hf i)).continuousOn.aestronglyMeasurable
          (hΩ i).measurableSet)
        (L ^ 2) ((ae_restrict_mem (hΩ i).measurableSet).mono (fun x hx => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (normGradSqFun_nonneg (g i) (f i) x)]
            using hgrad i x hx))
    unfold P ProbabilityTheory.cond
    exact hi.smul_measure (by simpa using hm.1)
  have hrestrict (i : ι) : (P i).restrict (Ω i) = P i := by
    dsimp only [P, ProbabilityTheory.cond]
    rw [Measure.restrict_smul, Measure.restrict_restrict (hΩ i).measurableSet, inter_self]
  have hdiff (r : ℝ) (hr : r ≤ R) (i : ι) :
      (∫ x in Ω i \ riemannianBallOf (g i) (o i) r, normGradSqFun (g i) (f i) x ∂P i) =
        (∫ x, normGradSqFun (g i) (f i) x ∂P i) -
          ∫ x in riemannianBallOf (g i) (o i) r, normGradSqFun (g i) (f i) x ∂P i := by
    have hB : MeasurableSet (riemannianBallOf (g i) (o i) r) :=
      (isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const).measurableSet
    rw [setIntegral_sdiff (s := Ω i) hB
      (hFi i).integrableOn (riemannianBallOf_mono (g i) (o i) hr)]
    rw [hrestrict]
  have htails := tendstoUniformly_annular_normGradSq_average_zero N g hg o hq hR hRic f hf hgrad
  have huniform : TendstoUniformly
      (fun r i => ∫ x in riemannianBallOf (g i) (o i) r, normGradSqFun (g i) (f i) x ∂P i)
      (fun i => ∫ x, normGradSqFun (g i) (f i) x ∂P i) (𝓝[<] R) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have htailε := Metric.tendstoUniformly_iff.mp htails ε hε
    filter_upwards [htailε, self_mem_nhdsWithin] with r hr hrR
    intro i
    rw [dist_eq_norm, ← hdiff r hrR.le i]
    simpa only [dist_eq_norm, zero_sub, norm_neg] using hr i
  apply huniform.tendsto_of_eventually_tendsto _ (tendsto_integral_ball_left ν z he)
  have hpos : ∀ᶠ r in 𝓝[<] R, 0 < r := nhdsWithin_le_nhds (Ioi_mem_nhds hR)
  filter_upwards [hpos, self_mem_nhdsWithin] with r hr hrR
  exact hinterior r hr hrR

end RicciFlow.Analysis.Estimates
