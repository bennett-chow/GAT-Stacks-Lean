/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricConvergence
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import RicciFlow.Analysis.Heat.SmoothKernelMeasure

/-!
# The density identity for limits of measures with converging densities

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.23,
proof of Claim 9.23.4(a) (`Cl_chi_infty_basic_prop_a`), recorded in Claim 9.23.4(c) on the dense
set of times `Q` and extended to all times in Claim 9.23.8(a) (`Cl_chi_chart_a`). The step is:
the pulled-back measures `d((φ_{i,t})^* μ_{i,t}) = (v_i ∘ φ_i) d(φ_i^* g^i_t)` converge weakly to
`d((φ_{∞,t})^* μ_{∞,t})`, the densities `v_i ∘ φ_i` converge locally uniformly to `v'` and the
metrics `φ_i^* g^i_t` converge locally to `g'_t`; hence `d((φ_{∞,t})^* μ_{∞,t}) = v'_t dg'_t`.

This file proves the step for an arbitrary smooth manifold `N` (Hausdorff, σ-compact, modelled
on a finite-dimensional space) with its Borel structure (`borelOf`). Only `C⁰` convergence of the
metrics is used (`MetricCPConvergenceOn K 0` on every compact set, for any smooth reference
metric), only locally uniform convergence of the densities (no sign condition: the densities
enter through `ENNReal.ofReal`), and only vague convergence of the measures, tested against
nonnegative continuous compactly supported functions on `N`.

## Main results

- `tendsto_lintegral_withDensity_of_metricCPConvergenceOn`,
  `tendsto_integral_withDensity_of_metricCPConvergenceOn`: the measures `w_k dvol(h_k)` converge
  vaguely to `w dvol(h)` (DifferentialGeometry's dominated convergence under `C⁰` metric
  convergence, `tendsto_setLIntegral_of_dominated_convergence_of_metricDerivNorm`).
- `eq_withDensity_of_tendsto_integral`: **the density identity.** A locally finite vague limit of
  the measures `w_k dvol(h_k)` is `w dvol(h)` (uniqueness of regular measures with given integrals
  of compactly supported continuous functions, `Measure.ext_of_integral_eq_on_compactlySupported`).
- `comap_eq_withDensity_of_tendsto_integral`: **the paper's form `φ_t^* μ = v' dg'_t`.** Stage
  measures on arbitrary spaces pulled back by arbitrary maps, with densities `w_k` against
  `dvol(h_k)`; the limit measure pulled back by an open embedding `ι : N → Y`.
- `comap_eq_withDensity_of_tendsto_integral_of_isOpenEmbedding`: the same for measures on one
  Hausdorff space `X` and one open embedding `ι : N → X`, with vague convergence tested against
  functions supported in `ι(N)`.
- `continuous_extend_zero_of_isOpenEmbedding`, `integral_extend_zero_eq_integral_comap`:
  extension by zero along an open embedding.
-/

open Set Filter Function MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

section Extension

/-- **Extension by zero along an open embedding is continuous** for a continuous function with
compact support, when the target is Hausdorff. -/
theorem continuous_extend_zero_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {ι : X → Y} (hι : IsOpenEmbedding ι) {f : X → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) : Continuous (extend ι f 0) := by
  refine continuous_of_tsupport fun y hy => ?_
  obtain ⟨x, -, rfl⟩ := hfc.tsupport_extend_zero_subset hι.continuous hy
  rw [← hι.continuousAt_iff, extend_comp hι.injective]
  exact hf.continuousAt

/-- **Integrating the extension by zero along a measurable embedding** `ι` against `ν` is
integrating against the pulled-back measure `ν.comap ι`. -/
theorem integral_extend_zero_eq_integral_comap {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ι : X → Y} (hι : MeasurableEmbedding ι) (ν : Measure Y) (f : X → ℝ) :
    ∫ y, extend ι f 0 y ∂ν = ∫ x, f x ∂ν.comap ι := by
  have h0 : ∀ y, y ∉ range ι → extend ι f 0 y = 0 := fun y hy => extend_apply' (f := ι) f 0 y hy
  calc ∫ y, extend ι f 0 y ∂ν = ∫ y in range ι, extend ι f 0 y ∂ν :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
    _ = ∫ y, extend ι f 0 y ∂(ν.comap ι).map ι := by rw [hι.map_comap]
    _ = ∫ x, extend ι f 0 (ι x) ∂ν.comap ι := hι.integral_map _
    _ = ∫ x, f x ∂ν.comap ι := by simp only [hι.injective.extend_apply]

end Extension

attribute [local instance] borelOf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace N] in
/-- `C⁰` convergence of metrics on a compact set `K`, measured with any reference metric, makes
the pointwise order-zero error measured with the limit metric tend to `0` uniformly on `K`. -/
theorem tendstoUniformlyOn_metricDerivNorm_zero {hs : ℕ → SmoothRiemannianMetric I N}
    {h hRef : SmoothRiemannianMetric I N} {K : Set N} (hK : IsCompact K)
    (hconv : MetricCPConvergenceOn K 0 hs h hRef) :
    TendstoUniformlyOn (fun k x => metricDerivNorm (I := I) 0 (hs k) h h x) (fun _ => 0)
      atTop K := by
  have hc := hconv.change_reference hK h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := hc ε hε
  filter_upwards [eventually_ge_atTop k₀] with k hk x hx
  have h0 : 0 ≤ metricDerivNorm (I := I) 0 (hs k) h h x := Real.sqrt_nonneg _
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg h0]
  exact (derivNorm_le_sup hK le_rfl (hs k) h h hx).trans_lt (hk₀ k hk)

/-- **Vague convergence of `w_k dvol(h_k)` (Lebesgue form).** If the metrics `h_k` converge to `h`
in `C⁰` on every compact set (measured with any reference metric `hRef`) and the continuous
densities `w_k` converge locally uniformly to `w'`, then for every continuous compactly supported
`f`, `∫ f⁺ w_k⁺ dvol(h_k) → ∫ f⁺ w'⁺ dvol(h)`. -/
theorem tendsto_lintegral_withDensity_of_metricCPConvergenceOn
    {hs : ℕ → SmoothRiemannianMetric I N} {h hRef : SmoothRiemannianMetric I N}
    (hmetric : ∀ K : Set N, IsCompact K → MetricCPConvergenceOn K 0 hs h hRef)
    {w : ℕ → N → ℝ} {w' : N → ℝ} (hw : ∀ k, Continuous (w k))
    (hwlim : TendstoLocallyUniformly w w' atTop) {f : N → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (f x) ∂(riemannianVolumeMeasure I N (hs k)).withDensity
        fun x => ENNReal.ofReal (w k x)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂(riemannianVolumeMeasure I N h).withDensity
        fun x => ENNReal.ofReal (w' x))) := by
  have : BorelSpace N := borelSpace_borelOf N
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I N h) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  have hw' : Continuous w' := hwlim.continuous (Frequently.of_forall hw)
  have hK : IsCompact (tsupport f) := hfc
  have hrw (g : SmoothRiemannianMetric I N) (ρ : N → ℝ) (hρ : Continuous ρ) :
      ∫⁻ x, ENNReal.ofReal (f x) ∂(riemannianVolumeMeasure I N g).withDensity
        (fun x => ENNReal.ofReal (ρ x)) =
      ∫⁻ x in tsupport f, ENNReal.ofReal (ρ x) * ENNReal.ofReal (f x)
        ∂riemannianVolumeMeasure I N g := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ.measurable.ennreal_ofReal
      hf.measurable.ennreal_ofReal]
    refine (setLIntegral_eq_of_support_subset ((support_mul_subset_right _ _).trans ?_)).symm
    intro x hx
    refine subset_tsupport f fun h0 => hx ?_
    simp only [h0, ENNReal.ofReal_zero]
  rw [hrw h w' hw']
  refine Tendsto.congr (fun k => (hrw (hs k) (w k) (hw k)).symm) ?_
  obtain ⟨Cw, hCw⟩ := hK.exists_bound_of_continuousOn hw'.continuousOn
  obtain ⟨Cf, hCf⟩ := hf.bounded_above_of_compact_support hfc
  have hev : ∀ᶠ k in atTop, ∀ x ∈ tsupport f, dist (w' x) (w k x) < 1 :=
    Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hwlim _ hK) 1 one_pos
  refine tendsto_setLIntegral_of_dominated_convergence_of_metricDerivNorm hs h hK.measurableSet
    (tendstoUniformlyOn_metricDerivNorm_zero hK (hmetric _ hK))
    (fs := fun k x => ENNReal.ofReal (w k x) * ENNReal.ofReal (f x))
    (f := fun x => ENNReal.ofReal (w' x) * ENNReal.ofReal (f x))
    (fun _ => ENNReal.ofReal (Cw + 1) * ENNReal.ofReal Cf)
    (Eventually.of_forall fun k =>
      ((hw k).measurable.ennreal_ofReal.mul hf.measurable.ennreal_ofReal).aemeasurable) ?_ ?_ ?_
  · filter_upwards [hev] with k hk
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
    · have h1 := hk x hx
      have h2 := hCw x hx
      rw [Real.dist_eq] at h1
      rw [Real.norm_eq_abs] at h2
      have h3 := abs_sub_abs_le_abs_sub (w k x) (w' x)
      rw [abs_sub_comm] at h3
      linarith [le_abs_self (w k x)]
    · exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hCf x)
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      hK.measure_lt_top.ne
  · exact Eventually.of_forall fun x => ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_ofReal.tendsto _).comp
        (hwlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)))
      (Or.inr ENNReal.ofReal_ne_top)

/-- **Vague convergence of `w_k dvol(h_k)` (Bochner form).** Under the hypotheses of
`tendsto_lintegral_withDensity_of_metricCPConvergenceOn`, for every nonnegative continuous
compactly supported `f`, `∫ f d(w_k⁺ dvol(h_k)) → ∫ f d(w'⁺ dvol(h))`. -/
theorem tendsto_integral_withDensity_of_metricCPConvergenceOn
    {hs : ℕ → SmoothRiemannianMetric I N} {h hRef : SmoothRiemannianMetric I N}
    (hmetric : ∀ K : Set N, IsCompact K → MetricCPConvergenceOn K 0 hs h hRef)
    {w : ℕ → N → ℝ} {w' : N → ℝ} (hw : ∀ k, Continuous (w k))
    (hwlim : TendstoLocallyUniformly w w' atTop) {f : N → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hf0 : 0 ≤ f) :
    Tendsto (fun k => ∫ x, f x ∂(riemannianVolumeMeasure I N (hs k)).withDensity
        fun x => ENNReal.ofReal (w k x)) atTop
      (𝓝 (∫ x, f x ∂(riemannianVolumeMeasure I N h).withDensity
        fun x => ENNReal.ofReal (w' x))) := by
  have : BorelSpace N := borelSpace_borelOf N
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  have : IsLocallyFiniteMeasure (riemannianVolumeMeasure I N h) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure h
  have hw' : Continuous w' := hwlim.continuous (Frequently.of_forall hw)
  have : IsLocallyFiniteMeasure ((riemannianVolumeMeasure I N h).withDensity
      fun x => ENNReal.ofReal (w' x)) := IsLocallyFiniteMeasure.withDensity_ofReal hw'
  have hint : Integrable f ((riemannianVolumeMeasure I N h).withDensity
      fun x => ENNReal.ofReal (w' x)) := hf.integrable_of_hasCompactSupport hfc
  have hrw (μ : Measure N) : ∫ x, f x ∂μ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable
  simp only [hrw]
  exact (ENNReal.tendsto_toReal hint.lintegral_lt_top.ne).comp
    (tendsto_lintegral_withDensity_of_metricCPConvergenceOn hmetric hw hwlim hf hfc)

/-- **The density identity** (Bamler, proof of Claim 9.23.4(a); Claims 9.23.4(c), 9.23.8(a)). Let
the metrics `h_k` converge to `h` in `C⁰` on every compact subset of `N` (measured with any
reference metric `hRef`) and let the continuous densities `w_k` converge locally uniformly to
`w'`. If the measures `w_k dvol(h_k)` converge vaguely to a locally finite measure `β`, tested
against nonnegative continuous compactly supported functions, then `β = w' dvol(h)` (densities
taken through `ENNReal.ofReal`). -/
theorem eq_withDensity_of_tendsto_integral
    {hs : ℕ → SmoothRiemannianMetric I N} {h hRef : SmoothRiemannianMetric I N}
    (hmetric : ∀ K : Set N, IsCompact K → MetricCPConvergenceOn K 0 hs h hRef)
    {w : ℕ → N → ℝ} {w' : N → ℝ} (hw : ∀ k, Continuous (w k))
    (hwlim : TendstoLocallyUniformly w w' atTop) (β : Measure N) [IsLocallyFiniteMeasure β]
    (hβ : ∀ f : N → ℝ, Continuous f → HasCompactSupport f → 0 ≤ f →
      Tendsto (fun k => ∫ x, f x ∂(riemannianVolumeMeasure I N (hs k)).withDensity
        fun x => ENNReal.ofReal (w k x)) atTop (𝓝 (∫ x, f x ∂β))) :
    β = (riemannianVolumeMeasure I N h).withDensity fun x => ENNReal.ofReal (w' x) := by
  have : BorelSpace N := borelSpace_borelOf N
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  have : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace I N
  have : IsLocallyFiniteMeasure (riemannianVolumeMeasure I N h) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure h
  have hw' : Continuous w' := hwlim.continuous (Frequently.of_forall hw)
  have : IsLocallyFiniteMeasure ((riemannianVolumeMeasure I N h).withDensity
      fun x => ENNReal.ofReal (w' x)) := IsLocallyFiniteMeasure.withDensity_ofReal hw'
  have hpos : ∀ f : N → ℝ, Continuous f → HasCompactSupport f → 0 ≤ f →
      ∫ x, f x ∂β = ∫ x, f x ∂(riemannianVolumeMeasure I N h).withDensity
        fun x => ENNReal.ofReal (w' x) := fun f hf hfc hf0 =>
    tendsto_nhds_unique (hβ f hf hfc hf0)
      (tendsto_integral_withDensity_of_metricCPConvergenceOn hmetric hw hwlim hf hfc hf0)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have hfp : Continuous fun x => max (f x) 0 := f.continuous.max continuous_const
  have hfn : Continuous fun x => max (-f x) 0 := f.continuous.neg.max continuous_const
  have hcp : HasCompactSupport fun x => max (f x) 0 :=
    f.hasCompactSupport.comp_left (g := fun a => max a 0) (by simp)
  have hcn : HasCompactSupport fun x => max (-f x) 0 :=
    f.hasCompactSupport.comp_left (g := fun a => max (-a) 0) (by simp)
  have hsplit (μ : Measure N) [IsFiniteMeasureOnCompacts μ] :
      ∫ x, f x ∂μ = ∫ x, max (f x) 0 ∂μ - ∫ x, max (-f x) 0 ∂μ := by
    rw [← integral_sub (hfp.integrable_of_hasCompactSupport hcp)
      (hfn.integrable_of_hasCompactSupport hcn)]
    simp only [max_zero_sub_max_neg_zero_eq_self]
  rw [hsplit β, hsplit, hpos _ hfp hcp fun x => le_max_right _ _,
    hpos _ hfn hcn fun x => le_max_right _ _]

/-- **The density identity for pulled-back measures** (Bamler, Claims 9.23.4(c) and 9.23.8(a):
`d((φ_{∞,t})^* μ_t) = v'_t dg'_t`). Stage `k`: a measure `ν k` on any measurable space `X k`
whose pull-back by any map `ι k : N → X k` is `w_k dvol(h_k)`. Limit: a locally finite measure
`ν'` on a Borel space `Y` and an open embedding `ι' : N → Y`. If the metrics converge in `C⁰` on
compacts, the continuous densities converge locally uniformly to `w'`, and the pulled-back
measures converge vaguely to `ν'.comap ι'` (nonnegative continuous compactly supported tests on
`N`), then `ν'.comap ι' = w' dvol(h)`. -/
theorem comap_eq_withDensity_of_tendsto_integral
    {hs : ℕ → SmoothRiemannianMetric I N} {h hRef : SmoothRiemannianMetric I N}
    (hmetric : ∀ K : Set N, IsCompact K → MetricCPConvergenceOn K 0 hs h hRef)
    {w : ℕ → N → ℝ} {w' : N → ℝ} (hw : ∀ k, Continuous (w k))
    (hwlim : TendstoLocallyUniformly w w' atTop)
    {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)] (ι : ∀ k, N → X k) (ν : ∀ k, Measure (X k))
    (hν : ∀ k, (ν k).comap (ι k) =
      (riemannianVolumeMeasure I N (hs k)).withDensity fun x => ENNReal.ofReal (w k x))
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ι' : N → Y}
    (hι' : IsOpenEmbedding ι') (ν' : Measure Y) [IsLocallyFiniteMeasure ν']
    (hconv : ∀ f : N → ℝ, Continuous f → HasCompactSupport f → 0 ≤ f →
      Tendsto (fun k => ∫ x, f x ∂(ν k).comap (ι k)) atTop (𝓝 (∫ x, f x ∂ν'.comap ι'))) :
    ν'.comap ι' = (riemannianVolumeMeasure I N h).withDensity fun x => ENNReal.ofReal (w' x) := by
  have : BorelSpace N := borelSpace_borelOf N
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  have : IsFiniteMeasureOnCompacts (ν'.comap ι') :=
    IsFiniteMeasureOnCompacts.comap' ν' hι'.continuous hι'.measurableEmbedding
  exact eq_withDensity_of_tendsto_integral hmetric hw hwlim _ fun f hf hfc hf0 => by
    simpa only [hν] using hconv f hf hfc hf0

/-- **The density identity on a common ambient space.** Let `ν k`, `ν'` be measures on a Hausdorff
Borel space `X`, `ν'` locally finite, and `ι : N → X` an open embedding with
`(ν k).comap ι = w_k dvol(h_k)`. If the metrics converge in `C⁰` on compacts, the continuous
densities converge locally uniformly to `w'`, and `∫ F dν_k → ∫ F dν'` for every nonnegative
continuous compactly supported `F` with `tsupport F ⊆ ι(N)`, then `ν'.comap ι = w' dvol(h)`. -/
theorem comap_eq_withDensity_of_tendsto_integral_of_isOpenEmbedding
    {hs : ℕ → SmoothRiemannianMetric I N} {h hRef : SmoothRiemannianMetric I N}
    (hmetric : ∀ K : Set N, IsCompact K → MetricCPConvergenceOn K 0 hs h hRef)
    {w : ℕ → N → ℝ} {w' : N → ℝ} (hw : ∀ k, Continuous (w k))
    (hwlim : TendstoLocallyUniformly w w' atTop)
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ι : N → X} (hι : IsOpenEmbedding ι) (ν : ℕ → Measure X) (ν' : Measure X)
    [IsLocallyFiniteMeasure ν']
    (hν : ∀ k, (ν k).comap ι =
      (riemannianVolumeMeasure I N (hs k)).withDensity fun x => ENNReal.ofReal (w k x))
    (hconv : ∀ F : X → ℝ, Continuous F → HasCompactSupport F → tsupport F ⊆ range ι → 0 ≤ F →
      Tendsto (fun k => ∫ y, F y ∂ν k) atTop (𝓝 (∫ y, F y ∂ν'))) :
    ν'.comap ι = (riemannianVolumeMeasure I N h).withDensity fun x => ENNReal.ofReal (w' x) := by
  have : BorelSpace N := borelSpace_borelOf N
  refine comap_eq_withDensity_of_tendsto_integral (X := fun _ => X) hmetric hw hwlim
    (fun _ => ι) ν hν hι ν' fun f hf hfc hf0 => ?_
  have key (μ : Measure X) : ∫ x, f x ∂μ.comap ι = ∫ y, extend ι f 0 y ∂μ :=
    (integral_extend_zero_eq_integral_comap hι.measurableEmbedding μ f).symm
  simp only [key]
  refine hconv _ (continuous_extend_zero_of_isOpenEmbedding hι hf hfc)
    (hfc.extend_zero hι.continuous)
    ((hfc.tsupport_extend_zero_subset hι.continuous).trans (image_subset_range _ _)) fun y => ?_
  by_cases hy : ∃ x, ι x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [hι.injective.extend_apply]
    exact hf0 x
  · rw [extend_apply' _ _ _ hy]

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
