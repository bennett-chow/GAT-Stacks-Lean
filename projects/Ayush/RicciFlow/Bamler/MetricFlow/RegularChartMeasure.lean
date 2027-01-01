/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Bamler.MetricFlow.RegularPartTwoPoint

/-!
# Regular charts and measures

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.19
(`Lem_HK_regular_weak`): the measure-theoretic inputs of its metric lane (blueprint bp919,
nodes S2, BB1 and Z0).

## Not in this file

Lemma 9.19, and hence Proposition 9.16, is **not** proved here, nor in `RegularChartIntrinsic`:
these two modules supply inputs of its metric lane. Status (blueprint bp919), all done, each
unconditional (the pairing of Claim 9.19.1 is the integration lead's
`RegularChart.antitoneOn_integral_mul_of_locallyLipschitz`, IC-47, fed by the chart-Lipschitz
barrier, IC-44):
- CP2: Claim 9.19.1, `RegularChart.exists_mul_measure_image_ball_le_initial`
  (`RegularChartBarrierPairing`);
- CP3: Lemma 9.19(a), `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt`
  (`RegularPartKernelSpeed`);
- CP4: Lemma 9.19(b) (W0, P1 and the assembly W1, BB2–BB5, H1),
  `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`
  (`RegularPartKernelSpeedBHeadline`);
- S7, the bridge `RegularBallsAgreeAt → ChartBallsAgreeAt`,
  `RegularChart.chartBallsAgreeAt_of_regularBallsAgreeAt` (`RegularPartKernelSpeedBBridge`),
  which produces `RegularChart.ChartBallsAgreeAt` on the Proposition 9.17(c) side of
  Lemma 9.19(b);
- Proposition 9.16(a) (`RegularPartKernelSpeedBDimFree`), and Proposition 9.16(b) and the bundled
  Proposition 9.16 (`RegularPartKernelSpeedBProp916`).

## Slice maps and the chart/metric-flow integral transfer (S2)

Let `φ` be a regular chart and `t` a time of its interval that is a left-accumulation time of `I`
(every time, when `I` is left-open). The slice map `φ_t : M' → X_t` is continuous (condition (3)
of Definition 9.11: a local isometry from the length distance of `g'_t`), injective, and open
(condition (2), `RegularChart.isOpenMap_slice`); so it is an open embedding
(`RegularChart.isOpenEmbedding_slice`) and a measurable embedding for the Borel structures
(`RegularChart.measurableEmbedding_slice`). Hence a measure `ν` on `X_t` with
`φ_t^* ν = w dg'_t` (the identity of condition (5) and of Theorem 9.12(d),
`RegularChart.exists_conjugateDensity`) satisfies:
- `ν(φ_t(B)) = ∫_B w dg'_t` for every Borel `B ⊆ M'` (`RegularChart.measure_image_slice`);
- `∫ f dν = ∫ w (f ∘ φ_t) dg'_t` for every Borel `f ≥ 0` vanishing off `φ_t(M')`
  (`RegularChart.lintegral_eq_lintegral_slice`; `RegularChart.integral_eq_integral_slice` for
  real-valued `f ≥ 0` and a density `w = v ≥ 0`);
- `∫ ũ dν = ∫ v u dg'_t` for the transport `ũ = u ∘ φ_t⁻¹`, extended by `0`, of a continuous
  `u ≥ 0` on `M'` (`RegularChart.integral_sliceData`): the form in which the pairing
  `∫ u_t v_t dg'_t` of the proof of Claim 9.19.1 is read on `X`.

The blueprint states the transfer for `f` with values in `[0, 1]` vanishing off `φ_t(K)` with `K`
compact; neither the bound nor the compactness is needed.

## Chebyshev's inequality at an `H`-center (BB1)

`kernel_compl_ball_le_of_isHCenter`: if `z ∈ X_s` is an `H`-center of `x ∈ X_t`, then
`ν_{x;s}(X_s ∖ B(z, r)) ≤ H (t - s) / r²`. This is the step of the proof of Lemma 9.19(b) with the
centred variance `Var(δ_{x(t₁)}, ν_{y;t₁})` (blueprint correction C1).

## Backward kernels along a `0`-dimensional chart (Z0)

`RegularChart.kernel_eq_dirac_of_dim_eq_zero`: along a `0`-dimensional regular chart the backward
kernel is the Dirac mass at the chart point, `ν_{φ_{t₂}(p);t₁} = δ_{φ_{t₁}(p)}`, if initial data
are attained along regular charts (`InitialDataAttainment`, which holds for `H`-concentrated flows:
`RegularChart.kernel_eq_dirac_of_dim_eq_zero_of_isHConcentrated`). This is the case `n = 0` of
Lemma 9.19(a), which the heat-kernel barrier of Bamler I excludes. Proof: the heat flow
`u_s = ∫ 1_{{φ_{t₁}(p)}} dν_{·;t₁}` pulled back by `φ` solves the heat equation (condition (4)),
whose Laplacian vanishes in dimension `0`, so `s ↦ u_s(φ_s(p))` is constant on `(t₁, t₂]`; as
`s ↘ t₁` it tends to `u_{t₁}(φ_{t₁}(p)) = 1`, because `{φ_{t₁}(p)}` is open in `X_{t₁}`. So
`ν_{φ_{t₂}(p);t₁}({φ_{t₁}(p)}) = 1`. The blueprint's argument (`□* v = -∂_t v`) uses the conjugate
density instead; the heat-flow route avoids the Riemannian volume of `ℝ⁰`.

## Non-vacuity

In `RegularChartMeasureExamples`: on the shrinking round sphere (`sphereFlow`, `sphereChart`),
the integral transfer for the backward kernels of a point, and Chebyshev's inequality at an
`H`-center; and Z0 on a `0`-dimensional regular chart over the nondegenerate interval `ℝ`
(`onePointChart`, on the one-point flow).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

namespace RegularChart

variable (φ : F.RegularChart)

section Slice

/-- **Slice maps of a regular chart are continuous**: by condition (3) of Definition 9.11, `φ_t`
is a local isometry from the length distance of `g'_t`, which is continuous. -/
theorem continuous_slice (t : φ.times) : Continuous (φ.slice t) := by
  refine continuous_iff_continuousAt.2 fun z => Metric.continuousAt_iff'.2 fun ε hε => ?_
  filter_upwards [φ.eventually_edist_slice_lt t.2 z hε] with a ha
  exact edist_lt_ofReal.1 ha

/-- **Slice maps are open embeddings at left-accumulation times**: continuous, injective
(condition (2)) and open (`isOpenMap_slice`). -/
theorem isOpenEmbedding_slice {t : ℝ} (ht : t ∈ φ.times) (hacc : IsLeftAccumulationTime I t) :
    IsOpenEmbedding (φ.slice ⟨t, ht⟩) :=
  .of_continuous_injective_isOpenMap (φ.continuous_slice _) (φ.injective_slice _)
    (φ.isOpenMap_slice ht hacc)

/-- **Slice maps are measurable embeddings at left-accumulation times**, for the Borel structures
of `M'` and of `X_t`. -/
theorem measurableEmbedding_slice {t : ℝ} (ht : t ∈ φ.times)
    (hacc : IsLeftAccumulationTime I t) : MeasurableEmbedding (φ.slice ⟨t, ht⟩) :=
  haveI := borelSpace_borelOf φ.Carrier
  (φ.isOpenEmbedding_slice ht hacc).measurableEmbedding

end Slice

section Transfer

variable {φ} {t : ℝ} (ht : t ∈ φ.times) (hacc : IsLeftAccumulationTime I t)
  {ν : Measure (F.Slice ⟨t, φ.times_subset ht⟩)}
include hacc

/-- **The mass of a chart image (S2).** At a left-accumulation time `t` of the chart interval, if
`φ_t^* ν = w dg'_t`, then `ν(φ_t(B)) = ∫_B w dg'_t` for every Borel `B ⊆ M'`. -/
theorem measure_image_slice {w : φ.Carrier → ℝ≥0∞}
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity w)
    {B : Set φ.Carrier} (hB : MeasurableSet B) :
    ν (φ.slice ⟨t, ht⟩ '' B) =
      ∫⁻ a in B, w a ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  rw [← (φ.measurableEmbedding_slice ht hacc).comap_apply, hν, withDensity_apply _ hB]

/-- **The chart/metric-flow integral transfer (S2).** At a left-accumulation time `t` of the chart
interval, if `φ_t^* ν = w dg'_t` with `w` Borel, then `∫ f dν = ∫ w (f ∘ φ_t) dg'_t` for every
Borel `f : X_t → [0, ∞]` vanishing off the chart image `φ_t(M')`. -/
theorem lintegral_eq_lintegral_slice {w : φ.Carrier → ℝ≥0∞} (hw : Measurable w)
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity w)
    {f : F.Slice ⟨t, φ.times_subset ht⟩ → ℝ≥0∞} (hf : Measurable f)
    (hf0 : ∀ y ∉ range (φ.slice ⟨t, ht⟩), f y = 0) :
    ∫⁻ y, f y ∂ν =
      ∫⁻ a, w a * f (φ.slice ⟨t, ht⟩ a)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  have he := φ.measurableEmbedding_slice ht hacc
  have hsupp : Function.support f ⊆ range (φ.slice ⟨t, ht⟩) := fun y hy => by
    by_contra h
    exact hy (hf0 y h)
  have hfm : Measurable fun a => f (φ.slice ⟨t, ht⟩ a) := hf.comp he.measurable
  rw [← setLIntegral_eq_of_support_subset hsupp, ← he.map_comap, he.lintegral_map, hν,
    lintegral_withDensity_eq_lintegral_mul _ hw hfm]
  rfl

/-- **The integral transfer for real functions (S2).** At a left-accumulation time `t` of the
chart interval, if `φ_t^* ν = v dg'_t` with `v ≥ 0` Borel, then `∫ f dν = ∫ v (f ∘ φ_t) dg'_t` for
every Borel `f ≥ 0` on `X_t` vanishing off the chart image `φ_t(M')`. -/
theorem integral_eq_integral_slice {v : φ.Carrier → ℝ} (hv : Measurable v) (hv0 : ∀ a, 0 ≤ v a)
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
        fun a => ENNReal.ofReal (v a))
    {f : F.Slice ⟨t, φ.times_subset ht⟩ → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hfr : ∀ y ∉ range (φ.slice ⟨t, ht⟩), f y = 0) :
    ∫ y, f y ∂ν =
      ∫ a, v a * f (φ.slice ⟨t, ht⟩ a)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  have he := φ.measurableEmbedding_slice ht hacc
  have h₁ : ∫ y, f y ∂ν = (∫⁻ y, ENNReal.ofReal (f y) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf.aestronglyMeasurable
  have h₂ : ∫ a, v a * f (φ.slice ⟨t, ht⟩ a)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) =
      (∫⁻ a, ENNReal.ofReal (v a * f (φ.slice ⟨t, ht⟩ a))
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun a => mul_nonneg (hv0 a) (hf0 _))
      (hv.mul (hf.comp he.measurable)).aestronglyMeasurable
  rw [h₁, h₂, lintegral_eq_lintegral_slice ht hacc hv.ennreal_ofReal hν hf.ennreal_ofReal
    fun y hy => by simp [hfr y hy]]
  congr 1
  exact lintegral_congr fun a => (ENNReal.ofReal_mul (hv0 a)).symm

/-- **The pairing with a transported chart function (S2).** At a left-accumulation time `t` of the
chart interval, if `φ_t^* ν = v dg'_t` with `v ≥ 0` Borel, then for every continuous `u ≥ 0` on
`M'`, its transport `ũ = u ∘ φ_t⁻¹` to `X_t`, extended by `0` (`sliceData`), has
`∫ ũ dν = ∫ v u dg'_t`. -/
theorem integral_sliceData {v : φ.Carrier → ℝ} (hv : Measurable v) (hv0 : ∀ a, 0 ≤ v a)
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
        fun a => ENNReal.ofReal (v a))
    {f : φ.Carrier → ℝ} (hf : Continuous f) (hf0 : ∀ a, 0 ≤ f a) :
    ∫ y, φ.sliceData ht f y ∂ν =
      ∫ a, v a * f a ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  classical
  have hnn : ∀ y, 0 ≤ φ.sliceData ht f y := fun y => by
    unfold sliceData
    split_ifs
    · exact hf0 _
    · exact le_rfl
  rw [integral_eq_integral_slice ht hacc hv hv0 hν (φ.measurable_sliceData ht hacc hf) hnn
    fun y hy => by rw [sliceData, dite_eq_right hy]]
  simp only [sliceData_slice]

end Transfer

end RegularChart

section Chebyshev

/-- **Chebyshev's inequality at an `H`-center (BB1).** If `z ∈ X_s` is an `H`-center of
`x ∈ X_t`, then `ν_{x;s}(X_s ∖ B(z, r)) ≤ H (t - s) / r²`: the `H`-center bounds the centred
variance `Var(δ_z, ν_{x;s})` (blueprint correction C1). -/
theorem kernel_compl_ball_le_of_isHCenter (F : MetricFlow.{u} I) {H : ℝ≥0} (s t : I)
    (hst : s ≤ t) {x : F.Slice t} {z : F.Slice s} (hz : F.IsHCenter H s t hst x z) {r : ℝ}
    (hr : 0 < r) :
    F.kernel s t hst x (Metric.ball z r)ᶜ ≤
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) / ENNReal.ofReal r ^ 2 :=
  (measure_compl_ball_le_metricVariance_div _ z hr).trans (ENNReal.div_le_div_right hz _)

end Chebyshev

namespace RegularChart

variable (φ : F.RegularChart)

section DimensionZero

/-- **Backward kernels along a `0`-dimensional chart (Z0; gives Lemma 9.19(a) for `n = 0`).**
Let `φ` be a regular chart of dimension `0`, `t₁ ≤ t₂` times of its interval, `t₁` a
left-accumulation time of `I`, and assume that initial data are attained along regular charts
(`InitialDataAttainment`). Then the backward kernel of `φ_{t₂}(p)` at time `t₁` is the Dirac mass
at `φ_{t₁}(p)`. See the module docstring for the proof. -/
theorem kernel_eq_dirac_of_dim_eq_zero (hatt : F.InitialDataAttainment) (hdim : φ.dim = 0)
    {t₁ t₂ : I} (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
    (hacc : IsLeftAccumulationTime I t₁) (h₁₂ : t₁ ≤ t₂) (p : φ.Carrier) :
    F.kernel t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p) = Measure.dirac (φ.slice ⟨t₁, h₁⟩ p) := by
  classical
  rcases eq_or_lt_of_le h₁₂ with h | hlt
  · subst h
    rw [F.kernel_refl, ProbabilityTheory.Kernel.id_apply]
  -- the indicator of the point `a = φ_{t₁}(p)` and its heat flow over `I' ∩ [t₁, ∞)`
  set a : F.Slice t₁ := φ.slice ⟨t₁, h₁⟩ p with ha
  have hJc : (φ.times ∩ Ici (t₁ : ℝ)).OrdConnected := φ.ordConnected_times.inter ordConnected_Ici
  let hJ : φ.times ∩ Ici (t₁ : ℝ) ⊆ I := φ.times_inter_Ici_subset t₁
  let t₁J : ↥(φ.times ∩ Ici (t₁ : ℝ)) := ⟨t₁, h₁, self_mem_Ici⟩
  let f : F.Slice t₁ → ℝ := ({a} : Set (F.Slice t₁)).indicator 1
  have hfm : Measurable f := measurable_one.indicator (measurableSet_singleton a)
  have hf01 : ∀ q, 0 ≤ f q ∧ f q ≤ 1 := fun q => by
    by_cases hq : q ∈ ({a} : Set (F.Slice t₁))
    · simp only [f, Set.indicator_of_mem hq, Pi.one_apply]
      exact ⟨zero_le_one, le_rfl⟩
    · simp only [f, Set.indicator_of_notMem hq]
      exact ⟨le_rfl, zero_le_one⟩
  have hfb : ∀ q, ‖f q‖ ≤ 1 := fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 q).1]
    exact (hf01 q).2
  let u : (F.restrict hJ).HeatFlow :=
    heatFlowOfInitial (F.restrict hJ) t₁J (fun t => t.2.2) f hfm 1 hfb
  have hu0 : u.value t₁J = f := heatFlowOfInitial_initial _ _ _ _ _ _ _
  have hub : ∃ C : ℝ, ∀ t y, |u.value t y| ≤ C := ⟨1, fun t y => by
    have hup : ∀ q, u.value t₁J q ≤ 1 := fun q => by
      rw [hu0]
      exact (hf01 q).2
    have hlo : ∀ q, (0 : ℝ) ≤ u.value t₁J q := fun q => by
      rw [hu0]
      exact (hf01 q).1
    rw [abs_of_nonneg (HeatFlow.ge_of_ge (F.restrict hJ) u t₁J t t.2.2 hlo y)]
    exact HeatFlow.le_of_le (F.restrict hJ) u t₁J t t.2.2 hup y⟩
  -- `{a}` is open in `X_{t₁}` (dimension `0`), so the initial function is continuous at `a`
  have hopen : IsOpen ({a} : Set (F.Slice t₁)) := by
    have h := φ.isOpenMap_slice h₁ hacc {p}
      (RicciFlow.Geometry.isOpen_singleton_of_eq_zero hdim p)
    rwa [image_singleton] at h
  have hcont : ContinuousAt (u.value t₁J) (φ.slice ⟨t₁, h₁⟩ p) := by
    rw [hu0]
    have heq : (fun _ => (1 : ℝ)) =ᶠ[𝓝 (φ.slice ⟨t₁, h₁⟩ p)] f :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds rfl) fun q hq => by
        simp only [f, Set.indicator_of_mem hq, Pi.one_apply]
    exact continuousAt_const.congr heq
  -- attainment of initial data: `s ↦ u_s(φ_s(p))` is continuous at `t₁` from the right
  have hs := (hatt φ t₁ h₁ hacc u hub p hcont).comp_of_eq (f := fun s : ℝ => (s, p))
    (Continuous.prodMk_left p).continuousWithinAt (fun s hs => ⟨hs, mem_univ _⟩) rfl
  -- condition (4): `s ↦ u_s(φ_s(p))` is constant on `(t₁, t₂]`, the Laplacian being `0`
  have hconst : ∀ c ∈ Ioc (t₁ : ℝ) t₂, φ.pullback hJ u c p = φ.pullback hJ u t₂ p := by
    intro c hc
    rcases eq_or_lt_of_le hc.2 with hct | hct
    · rw [hct]
    have hheat := φ.isHeatOn_of_heatFlow hJ hJc u hub (φ.pullback hJ u)
      (fun t ht ht' y => φ.pullback_of_mem hJ u ht ht' y) ⟨h₁, self_mem_Ici⟩ h₁ hc.1
      (⟨h₂, h₁₂⟩ : (t₂ : ℝ) ∈ φ.times ∩ Ici (t₁ : ℝ)) h₂ hc.2
    set g : ℝ → ℝ := fun s => φ.pullback hJ u s p with hg
    have hgc : ContinuousOn g (Icc c t₂) :=
      hheat.jointCont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => ⟨hs, mem_univ _⟩
    have hgd : ∀ s ∈ Ioo c (t₂ : ℝ), HasDerivAt g 0 s := fun s hs => by
      have h := hheat.equation s hs p
      rwa [φ.laplacianAt_eq_zero hdim, zero_mul, add_zero] at h
    obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hct hgc hgd
    have h := hξ.symm
    rw [div_eq_zero_iff, sub_eq_zero] at h
    exact (h.resolve_right (by linarith)).symm
  -- the limit `s ↘ t₁`
  have hlim : φ.pullback hJ u t₁ p = φ.pullback hJ u t₂ p := by
    have h₁' : Tendsto (fun s => φ.pullback hJ u s p) (𝓝[Ioc (t₁ : ℝ) t₂] (t₁ : ℝ))
        (𝓝 (φ.pullback hJ u t₁ p)) :=
      hs.mono fun s hs => ⟨φ.ordConnected_times.out h₁ h₂ (Ioc_subset_Icc_self hs), hs.1.le⟩
    have h₂' : Tendsto (fun s => φ.pullback hJ u s p) (𝓝[Ioc (t₁ : ℝ) t₂] (t₁ : ℝ))
        (𝓝 (φ.pullback hJ u t₂ p)) :=
      tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun s hs => (hconst s hs).symm)
    have := left_nhdsWithin_Ioc_neBot (show (t₁ : ℝ) < t₂ from hlt)
    exact tendsto_nhds_unique h₁' h₂'
  -- the values at the two ends
  have hV₁ : φ.pullback hJ u t₁ p = 1 := by
    rw [φ.pullback_of_mem hJ u ⟨h₁, self_mem_Ici⟩ h₁ p]
    change u.value t₁J a = 1
    rw [hu0]
    exact Set.indicator_of_mem (mem_singleton a) _
  have hV₂ : φ.pullback hJ u t₂ p = (F.kernel t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p)).real {a} := by
    rw [φ.pullback_of_mem hJ u ⟨h₂, h₁₂⟩ h₂ p]
    change ∫ y, f y ∂F.kernel t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p) = _
    exact integral_indicator_one (measurableSet_singleton a)
  -- the kernel is a probability measure of full mass at `a`
  have hκa : F.kernel t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p) {a} = 1 := by
    have h : (F.kernel t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p)).real {a} = 1 := by
      rw [← hV₂, ← hlim, hV₁]
    rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h
  have hκc : F.kernel t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p) {a}ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton a), hκa, tsub_self]
  refine Measure.ext fun s hs => ?_
  by_cases has : a ∈ s
  · rw [Measure.dirac_apply_of_mem has]
    exact le_antisymm prob_le_one (hκa ▸ measure_mono (singleton_subset_iff.2 has))
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem has]
    exact measure_mono_null (fun x hx (hxa : x ∈ ({a} : Set (F.Slice t₁))) =>
      has (by rwa [mem_singleton_iff.1 hxa] at hx)) hκc

/-- **Backward kernels along a `0`-dimensional chart (Z0; gives Lemma 9.19(a) for `n = 0`)**,
for `H`-concentrated flows: along a `0`-dimensional regular chart of an `H`-concentrated metric
flow, `ν_{φ_{t₂}(p);t₁} = δ_{φ_{t₁}(p)}` whenever `t₁ ≤ t₂` are times of the chart and `t₁` is a
left-accumulation time of `I`. -/
theorem kernel_eq_dirac_of_dim_eq_zero_of_isHConcentrated {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hdim : φ.dim = 0) {t₁ t₂ : I} (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
    (hacc : IsLeftAccumulationTime I t₁) (h₁₂ : t₁ ≤ t₂) (p : φ.Carrier) :
    F.kernel t₁ t₂ h₁₂ (φ.slice ⟨t₂, h₂⟩ p) = Measure.dirac (φ.slice ⟨t₁, h₁⟩ p) :=
  φ.kernel_eq_dirac_of_dim_eq_zero (initialDataAttainment_of_isHConcentrated hH) hdim h₁ h₂ hacc
    h₁₂ p

end DimensionZero

end RegularChart

end Bamler.MetricFlow

end
