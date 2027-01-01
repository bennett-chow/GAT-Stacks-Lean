/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelDef
import RicciFlow.Bamler.MetricFlow.Support
import RicciFlow.Bamler.MetricFlow.ForwardHeat
import RicciFlow.Bamler.MetricFlow.Pair
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Analysis.Parabolic.LocalPositivity.BackwardPotential
import RicciFlow.Geometry.RicciFlowConjugateHeat
import RicciFlow.Geometry.RicciFlowSolution
import RicciFlow.Geometry.Flow.RicciFlow.FixedFlowConjugateCompactness

/-!
# Positivity of the heat kernel on the regular part (Theorem 9.12(f), `K > 0`)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.12(f)
(`Thm_regular_part_XX_f`, `synthflow31-arxiv-2.tex` l.4982–4988; proof l.5106–5131) and
Definition 9.14 (l.5000–5002). Lane F-912f, step 2. Throughout, `𝒳` is a metric flow over a
left-open interval `I` (`hI`, `hIl`) and `K = regularPartHeatKernel` (module
`RegularPartHeatKernel`).

The paper's target `ℝ₊` of `K` is encoded as `[0, ∞)` in `IsRegularPartHeatKernel.nonneg`
(review R-912f of IC-30, advisory A1). This module settles the `(0, ∞)` reading as far as the
library's inputs allow. Parts of a flow that exchange no heat are already excluded by A1's
`NoSplit` dichotomy (`kernel_apply_eq_zero_of_eq_zero`, from Gaussian regularization), which makes
the intrinsic support `sliceSupport` independent of the later point.

## Main results

- `RegularChart.exists_isOpen_kernel_image_eq_zero`: the strong maximum principle for the backward
  equation `□* K(x;·) = 0` spreads a zero of `K(x;·)` at `φ(p, s)` to `ν_{x;s}(φ_s(U)) = 0` for
  an open `U ∋ p`.
- `regularPartHeatKernel_pos_iff_mem_sliceSupport`: **`K(x;y) > 0 ↔ y ∈ sliceSupport 𝔱(y)`** for
  `y ∈ R`, `𝔱(y) < 𝔱(x)`. So positivity at `y` does not depend on `x`
  (`regularPartHeatKernel_pos_iff_of_lt`).
- `regularPartHeatKernel_pos_of_support_eq_univ`: `K > 0` at times where some conjugate heat flow
  has full support.
- `mem_sliceSupport_of_initialDataAttainment`: regular points lie in the intrinsic support when
  chart heat flows attain their initial data (`InitialDataAttainment`).
- `regularPartHeatKernel_pos_of_isHConcentrated` (headline) and
  `RegularPartHeatKernel.pos_of_isHConcentrated`: **Theorem 9.12(f) with `ℝ₊ = (0, ∞)` for
  `H`-concentrated flows**, through `initialDataAttainment_of_isHConcentrated`.
- `Bamler.MetricFlowPair.regularPartHeatKernel_pos`: `K > 0` on the flow of a metric flow pair (its
  conjugate flow has full support). The §9.4 `Setting` corollary is in
  `RegularPartHeatKernelPositiveSetting`.

## Labels

- P: the strong maximum principle core, the characterization, `_iff_of_lt`,
  `_of_support_eq_univ`, `mem_sliceSupport_of_initialDataAttainment`.
- C given their hypotheses (the bare statement is false, see below):
  `regularPartHeatKernel_pos_of_initialDataAttainment` (`InitialDataAttainment F` is an added
  hypothesis, not a K), the `H`-concentration headline and its bundled form, and the pair theorem.
- False in general: `K > 0` for a bare metric flow over a left-open interval. In the ghost-sheet
  flow (scout S-TI3, verified by V-TI3) `K ≡ 0` on a regular component, which lies outside
  `sliceSupport`. By the characterization, `K > 0` on the domain is equivalent to
  `∀ y ∈ F.regularPart, y.point ∈ F.sliceSupport y.time`, which `InitialDataAttainment F` implies
  (R-TI input 3; it fails for that flow). Lean certificate, dimension-0 form (module
  `GhostTwoPoint`): `regularPartHeatKernel_ghostTwoPoint_eq_zero` and
  `not_initialDataAttainment_ghostTwoPoint`.

No §9 consumer needs strict positivity: every use reads `K ≥ 0`, or bounds `K` from above, or
concerns pair densities, whose positivity is proved separately.
-/

open Set Filter MeasureTheory Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

/-- **Strong maximum principle core.** If `K(x; φ(p, s)) = 0` at an admissible chart time
`s < 𝔱(x)`, then `ν_{x;s}` gives no mass to `φ_s(U)` for some open `U ∋ p` (the connected
component of `p`): the backward equation `□* K(x;·) = 0` spreads the zero forward on `U`. -/
theorem RegularChart.exists_isOpen_kernel_image_eq_zero (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (x : F.SpaceTime) {s : ℝ}
    (hs : s ∈ φ.openTimes) (hsx : s < x.time) {p : φ.Carrier}
    (hp : F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨s, hs.1⟩)) = 0) :
    ∃ U : Set φ.Carrier, IsOpen U ∧ p ∈ U ∧
      F.kernel ⟨s, φ.times_subset hs.1⟩ x.time hsx.le x.point (φ.slice ⟨s, hs.1⟩ '' U) = 0 := by
  have : LocallyConnectedSpace φ.Carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  obtain ⟨c, d, hc, hd, hcs, hsd⟩ := exists_kernelTimes_mem_Ioo hI hIl φ x hs hsx
  have hcd : c < d := hcs.trans hsd
  have hIcc : Icc c d ⊆ φ.times := fun r hr => φ.ordConnected_times.out hc.1 hd.1 hr
  have hRF := φ.isRicciFlowOn.mono hIcc
  have hv := φ.isConjugateHeatOn_kernelDensity x hc hd hcd.le
  rw [hRF.isConjugateHeatOn_iff Ioo_subset_Icc_self] at hv
  obtain ⟨hjs, -, -, hpde⟩ := hv
  have hg := (φ.isRicciFlowOn.mono (Ioo_subset_Icc_self.trans hIcc)).contMDiffOn_of_isOpen
    isOpen_Ioo
  have hR : ContinuousOn (fun q : ℝ × φ.Carrier => metricScalarAt (φ.metric q.1) q.2)
      (Ioo c d ×ˢ connectedComponent p) :=
    (hRF.isSolutionOn_closed hcd subset_rfl).scalarCont.mono
      (prod_mono Ioo_subset_Icc_self (subset_univ _))
  have hp0 : φ.kernelDensity x s p = 0 := by
    rw [← regularPartHeatKernel_toSpaceTime_eq hI hIl φ x hs hsx p]
    exact hp
  have hz := RicciFlow.Analysis.Parabolic.BackwardPositivity.conjugateHeat_zero_on_of_zero
    φ.metric hg isOpen_connectedComponent isConnected_connectedComponent.isPreconnected hR
    (φ.kernelDensity x) (hjs.mono (prod_mono subset_rfl (subset_univ _)))
    (fun σ hσ y _ => φ.kernelDensity_nonneg x
      ((φ.ordConnected_kernelTimes x.time).out hc hd ⟨hσ.1.le, hσ.2.le⟩) y)
    (fun σ hσ y _ => hpde σ hσ y) ⟨hcs, hsd⟩ mem_connectedComponent hp0
  refine ⟨connectedComponent p, isOpen_connectedComponent, mem_connectedComponent, ?_⟩
  have : BorelSpace φ.Carrier := borelSpace_borelOf φ.Carrier
  have hacc := isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset hs.1)
  have hme := φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hs.1⟩ hacc
  have hU : MeasurableSet (connectedComponent p) := isOpen_connectedComponent.measurableSet
  rw [← hme.comap_apply, comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ x hs hsx,
    withDensity_apply _ hU]
  refine setLIntegral_eq_zero hU fun q hq => ?_
  simp only [Pi.zero_apply]
  rw [regularPartHeatKernel_toSpaceTime_eq hI hIl φ x hs hsx q, hz s ⟨le_rfl, hsd⟩ q hq,
    ENNReal.ofReal_zero]

/-- **Characterization of the zeros of `K`.** For `y ∈ R` and `𝔱(y) < 𝔱(x)`,
`K(x;y) > 0` exactly when `y` lies in the intrinsic support `sliceSupport 𝔱(y)`, the common
support of all `ν_{x';𝔱(y)}`, `𝔱(x') > 𝔱(y)`. -/
theorem regularPartHeatKernel_pos_iff_mem_sliceSupport (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {x y : F.SpaceTime} (hy : y ∈ F.regularPart)
    (hyx : (y.time : ℝ) < x.time) :
    0 < F.regularPartHeatKernel x y ↔ y.point ∈ F.sliceSupport y.time := by
  obtain ⟨φ, hφ, ⟨p, s⟩, rfl⟩ := hy
  have hs : (s : ℝ) ∈ φ.openTimes := ⟨s.2, hφ⟩
  have hsx : (s : ℝ) < x.time := hyx
  have hacc := isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset s.2)
  change _ ↔ φ.slice s p ∈ F.sliceSupport ⟨s, φ.times_subset s.2⟩
  rw [sliceSupport_eq_kernel_support F ⟨s, φ.times_subset s.2⟩ x.time hsx x.point,
    Measure.mem_support_iff_forall]
  constructor
  · intro hpos U hU
    have hsk : (s : ℝ) ∈ φ.kernelTimes x.time :=
      φ.mem_kernelTimes_of_mem_nhdsWithin hI hφ (φ.times_subset s.2) x.time.2 hsx
    have hp : 0 < φ.kernelDensity x s p := by
      rw [← regularPartHeatKernel_toSpaceTime_eq hI hIl φ x hs hsx]
      exact hpos
    have := borelSpace_borelOf φ.Carrier
    have : (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).IsOpenPosMeasure :=
      riemannianVolumeMeasure_isOpenPosMeasure (φ.metric s)
    -- an open `W ∋ p` with `φ_s(W) ⊆ U` on which the density is positive
    set W := interior (φ.slice s ⁻¹' U) ∩ {q | 0 < φ.kernelDensity x s q}
    have hWo : IsOpen W :=
      isOpen_interior.inter (isOpen_lt continuous_const (φ.continuous_kernelDensity x hsk))
    have hpW : p ∈ W := ⟨mem_interior_iff_mem_nhds.2
      ((φ.continuous_slice_of_lipschitz s).continuousAt.preimage_mem_nhds hU), hp⟩
    have hWU : φ.slice s '' W ⊆ U := image_subset_iff.2 fun q hq => interior_subset hq.1
    refine lt_of_lt_of_le ?_ (measure_mono hWU)
    rw [← (φ.measurableEmbedding_slice_of_leftAccumulation s hacc).comap_apply,
      φ.comap_kernel_eq_withDensity_kernelDensity x hsk]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [withDensity_apply_eq_zero'
      (φ.continuous_kernelDensity x hsk).measurable.ennreal_ofReal.aemeasurable] at h0
    refine (hWo.measure_pos _ ⟨p, hpW⟩).ne' (measure_mono_null ?_ h0)
    exact fun q hq => ⟨(ENNReal.ofReal_pos.2 hq.2).ne', hq⟩
  · intro hmem
    refine (regularPartHeatKernel_nonneg hI hIl ⟨φ, hφ, ⟨p, s⟩, rfl⟩ hyx).lt_of_ne' fun h0 => ?_
    obtain ⟨U, hUo, hpU, hU0⟩ := φ.exists_isOpen_kernel_image_eq_zero hI hIl x hs hsx h0
    have hopen := (φ.isOpenEmbedding_slice_of_leftAccumulation s hacc).isOpenMap U hUo
    exact (hmem _ (hopen.mem_nhds (mem_image_of_mem _ hpU))).ne' hU0

/-- **Positivity of `K(x;y)` does not depend on the later point `x`.** -/
theorem regularPartHeatKernel_pos_iff_of_lt (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {x x' y : F.SpaceTime} (hy : y ∈ F.regularPart)
    (hyx : (y.time : ℝ) < x.time) (hyx' : (y.time : ℝ) < x'.time) :
    0 < F.regularPartHeatKernel x y ↔ 0 < F.regularPartHeatKernel x' y := by
  rw [regularPartHeatKernel_pos_iff_mem_sliceSupport hI hIl hy hyx,
    regularPartHeatKernel_pos_iff_mem_sliceSupport hI hIl hy hyx']

/-- **`K > 0` where a conjugate heat flow has full support.** If some conjugate heat flow `μ` has
full support at the time `𝔱(y)`, then `K(x;y) > 0` for all `y ∈ R` and `𝔱(y) < 𝔱(x)`. -/
theorem regularPartHeatKernel_pos_of_support_eq_univ (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (μ : F.ConjugateHeatFlow) {x y : F.SpaceTime}
    (hy : y ∈ F.regularPart) (hyx : (y.time : ℝ) < x.time)
    (hμ : (μ.probability y.time : Measure (F.Slice y.time)).support = univ) :
    0 < F.regularPartHeatKernel x y := by
  rw [regularPartHeatKernel_pos_iff_mem_sliceSupport hI hIl hy hyx,
    ← ConjugateHeatFlow.support_eq_sliceSupport F μ y.time x.time hyx, hμ]
  exact mem_univ _

/-- **Regular points lie in the intrinsic support**, given `InitialDataAttainment`. Off the
support, the heat flow from `𝔱(y)` with datum `1` on the open complement of `sliceSupport 𝔱(y)`
vanishes at all later times, so along the chart worldline of `y` it would jump from `1` to `0`.
A route lemma, and the bare-case statement under `InitialDataAttainment`; scout S-TI3's ghost
sheet shows that this hypothesis cannot be dropped: its ghost point is regular
(`ghostTwoPointGhost_mem_regularPart`) but outside the intrinsic support
(`ghostTwoPointGhost_not_mem_sliceSupport`). -/
theorem mem_sliceSupport_of_initialDataAttainment (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (hatt : F.InitialDataAttainment) {y : F.SpaceTime}
    (hy : y ∈ F.regularPart) : y.point ∈ F.sliceSupport y.time := by
  obtain ⟨φ, hφ, ⟨p, s⟩, rfl⟩ := hy
  replace hφ : φ.times ∈ 𝓝[I] (s : ℝ) := hφ
  have hsI : (s : ℝ) ∈ I := φ.times_subset s.2
  change φ.slice s p ∈ F.sliceSupport ⟨s, hsI⟩
  by_contra hns
  -- a later time exists, otherwise the intrinsic support is the whole slice
  obtain ⟨T, hT⟩ : ∃ T : I, (⟨s, hsI⟩ : I) < T := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    exact hns (by rw [sliceSupport_eq_univ_of_greatest F _ hno]; exact mem_univ _)
  set S : Set (F.Slice ⟨s, hsI⟩) := (F.sliceSupport ⟨s, hsI⟩)ᶜ
  have hSo : IsOpen S := (isClosed_sliceSupport F _).isOpen_compl
  have hJ := φ.times_inter_Ici_subset (s : ℝ)
  let s₀ : ↥(φ.times ∩ Ici (s : ℝ)) := ⟨s, s.2, self_mem_Ici⟩
  have hbd : ∀ z, ‖S.indicator (1 : F.Slice ⟨s, hsI⟩ → ℝ) z‖ ≤ 1 := fun z =>
    (norm_indicator_le_norm_self _ z).trans (by simp)
  -- the heat flow from time `s` with datum the indicator of `S`
  let u : (F.restrict hJ).HeatFlow := heatFlowOfInitial (F.restrict hJ) s₀ (fun t => t.2.2)
    (S.indicator 1) (measurable_one.indicator hSo.measurableSet) 1 hbd
  have hu0 : u.value s₀ = S.indicator 1 := heatFlowOfInitial_initial _ _ _ _ _ _ _
  have hut : ∀ (t : ℝ) (ht : t ∈ φ.times ∩ Ici (s : ℝ)), (s : ℝ) < t →
      ∀ z, u.value ⟨t, ht⟩ z = 0 := by
    intro t ht hst z
    change (∫ w, S.indicator 1 w ∂F.kernel _ _ _ z) = 0
    have h0 : F.kernel ⟨s, hsI⟩ ⟨t, hJ ht⟩ hst.le z S = 0 :=
      kernel_sliceSupport_compl F ⟨s, hsI⟩ ⟨t, hJ ht⟩ hst z
    rw [integral_indicator_one hSo.measurableSet, measureReal_def, h0, ENNReal.toReal_zero]
  have hcont : ContinuousAt (u.value s₀) (φ.slice s p) := by
    rw [hu0]
    exact continuousAt_const.congr (eventuallyEq_of_mem (hSo.mem_nhds hns)
      fun z hz => (indicator_of_mem hz _).symm)
  have hcw := hatt φ s s.2 (isLeftAccumulationTime_of_leftOpen hI hIl hsI) u ⟨1, fun t z => by
    have : IsProbabilityMeasure ((F.restrict hJ).kernel s₀ t t.2.2 z) :=
      ((F.restrict hJ).markov _ _ _).isProbabilityMeasure z
    change |∫ w, S.indicator 1 w ∂(F.restrict hJ).kernel s₀ t t.2.2 z| ≤ 1
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := (F.restrict hJ).kernel s₀ t t.2.2 z) (Eventually.of_forall hbd)⟩ p hcont
  have hg : ContinuousWithinAt (fun t : ℝ => φ.pullback hJ u t p) (φ.times ∩ Ici (s : ℝ)) s :=
    hcw.comp (f := fun t : ℝ => (t, p)) (x := (s : ℝ))
      (continuous_id.prodMk continuous_const).continuousWithinAt fun t ht => ⟨ht, mem_univ p⟩
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousWithinAt_iff.1 hg 1 one_pos
  -- a chart time `t ∈ (s, s + δ)`
  have hsT : (s : ℝ) < T := hT
  have hm : min (T : ℝ) (s + δ / 2) ∈ I ∩ Iio ((s : ℝ) + δ) :=
    ⟨hI.out hsI T.2 ⟨le_min hsT.le (by linarith), min_le_left _ _⟩,
      (min_le_right (T : ℝ) (s + δ / 2)).trans_lt (by linarith)⟩
  obtain ⟨t, ⟨-, htδ⟩, htφ, hst⟩ := exists_gt_mem_of_mem_nhdsWithin
    (hI.inter ordConnected_Iio) hφ inter_subset_left ⟨hsI, mem_Iio.2 (by linarith)⟩ hm
    (lt_min hsT (by linarith))
  have htJ : t ∈ φ.times ∩ Ici (s : ℝ) := ⟨htφ, mem_Ici.2 hst.le⟩
  have htδ' : t - s < δ := by have : t < (s : ℝ) + δ := htδ; linarith
  have h1 := hδu htJ (by rw [Real.dist_eq, abs_of_pos (by linarith)]; exact htδ')
  have h2 : φ.pullback hJ u t p = 0 := by
    rw [φ.pullback_of_mem hJ u htJ htφ]
    exact hut t htJ hst _
  have h3 : φ.pullback hJ u s p = 1 := by
    rw [φ.pullback_of_mem hJ u ⟨s.2, self_mem_Ici⟩ s.2]
    change u.value s₀ (φ.slice s p) = 1
    rw [hu0]
    exact indicator_of_mem hns _
  rw [h2, h3, Real.dist_eq] at h1
  norm_num at h1

/-- **`K > 0` given `InitialDataAttainment`** (R-TI input 3). Label: C given
`InitialDataAttainment F`, an added hypothesis (it fails for some flows, scout S-TI3). -/
theorem regularPartHeatKernel_pos_of_initialDataAttainment (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (hatt : F.InitialDataAttainment) {x y : F.SpaceTime}
    (hy : y ∈ F.regularPart) (hyx : (y.time : ℝ) < x.time) :
    0 < F.regularPartHeatKernel x y :=
  (regularPartHeatKernel_pos_iff_mem_sliceSupport hI hIl hy hyx).2
    (mem_sliceSupport_of_initialDataAttainment hI hIl hatt hy)

/-- **Journal Theorem 9.12(f) with `ℝ₊ = (0, ∞)` for `H`-concentrated flows.** On an
`H`-concentrated metric flow over a left-open interval, `K(x;y) > 0` for all `y ∈ R` and
`𝔱(y) < 𝔱(x)`. -/
theorem regularPartHeatKernel_pos_of_isHConcentrated (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0} (hH : F.IsHConcentrated H) {x y : F.SpaceTime}
    (hy : y ∈ F.regularPart) (hyx : (y.time : ℝ) < x.time) :
    0 < F.regularPartHeatKernel x y :=
  regularPartHeatKernel_pos_of_initialDataAttainment hI hIl
    (initialDataAttainment_of_isHConcentrated hH) hy hyx

/-- **The heat kernel of an `H`-concentrated flow is positive** (journal Definition 9.14,
Theorem 9.12(f) with `ℝ₊ = (0, ∞)`), bundled form: every heat kernel `K` of `𝒳` is positive on
its domain. -/
theorem RegularPartHeatKernel.pos_of_isHConcentrated (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (K : F.RegularPartHeatKernel) {x y : F.SpaceTime} (hy : y ∈ F.regularPart)
    (hyx : (y.time : ℝ) < x.time) : 0 < K.toFun x y := by
  rw [K.isRegularPartHeatKernel.eq_regularPartHeatKernel hI hIl hy hyx]
  exact regularPartHeatKernel_pos_of_isHConcentrated hI hIl hH hy hyx

/-- **`K > 0` on the flow of a metric flow pair** over a left-open interval: the pair's
conjugate heat flow has full support at every time. -/
theorem _root_.Bamler.MetricFlowPair.regularPartHeatKernel_pos {I₀ : Set ℝ}
    (P : Bamler.MetricFlowPair.{u} I₀) (hI : P.times.OrdConnected)
    (hIl : ∀ t ∈ P.times, ∃ s ∈ P.times, s < t) {x y : P.flow.SpaceTime}
    (hy : y ∈ P.flow.regularPart) (hyx : (y.time : ℝ) < x.time) :
    0 < P.flow.regularPartHeatKernel x y :=
  regularPartHeatKernel_pos_of_support_eq_univ hI hIl P.conjugate hy hyx (P.fullSupport y.time)

end Bamler.MetricFlow

end
