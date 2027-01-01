/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Bamler.Spacetime.TimeIndependence
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.RestrictionTopology
import RicciFlow.Geometry.Measure.PartialIsometryDensity

/-!
# The heat kernel on the regular part of a metric flow: existence, density and smoothness

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Theorem 9.12(f) (`Thm_regular_part_XX_f`) and Definition 9.14 (the heat kernel on a metric flow).
Throughout, `𝒳` is a metric flow over a left-open interval `I` (the standing assumption of
Section 9.2: `I` order-connected, `hI`, without least element, `hIl`), `R` is its regular part
(journal Definition 9.13, `regularPart`) and `ν_{x;s}` the conjugate heat kernel
(`F.kernel s t _ x`).

## Encoding of `dg_s` on `R_s`, without Theorem 9.12(a)

The volume measure `dg_s` of the slice `R_s` is that of the Riemannian metric `g_s` of the Ricci
flow spacetime `R` of Theorem 9.12(a), whose smooth structure is only conditional in the
repository (`regularPartSpacetimeOfTransitionsTimeIndependent`). As for the distance `d_{g_t}`
(`regularSliceEDist`, module `RegularSliceDistance`), `dg_s` is therefore read **chart-wise**: a
regular chart `φ` is admissible at `s` when `s ∈ openTimes φ` (`s ∈ I'` and `I' ∈ 𝓝[I] s`); the
slice images `φ_s(M')` of admissible charts cover exactly `R_s`
(`exists_slice_eq_of_mem_regularPart`, `RegularChart.slice_mem_regularPart`); and in such a chart
`dg_s` is the Riemannian volume measure of `g'_s` on `M'` (`riemannianVolumeMeasure`).

The statement `dν_{x;s} = K(x;·) dg_s on R_s` is encoded as: for every admissible chart `φ` at
`s < 𝔱(x)`,
`φ_s^* ν_{x;s} = K(x; φ_s(·)) dg'_s` (`Measure.comap` along the slice map, `withDensity`).
This is chart-independent: slice transitions are local Riemannian isometries
(`RegularChart.exists_sliceTransition_isometry`, local Myers–Steenrod), which preserve the volume
measure, so the densities read in two charts agree (`RegularChart.density_eq_of_slice_eq`). No
smooth structure on `R`, no `H`-concentration and no `TransitionsTimeIndependent` is used.

## Encoding of `K`

`regularPartHeatKernel F x y` is defined at `y ∈ R` with `𝔱(y) < 𝔱(x)` from a chosen regular chart
`φ` witnessing `y ∈ R` (journal Definition 9.11): it is the value at `y` of the density, given by
Definition 9.11 (5), of the conjugate heat flow `s ↦ ν_{x;s}` (`kernelFlowFrom`) pulled back by
`φ`. Elsewhere it is `0`. By chart independence the choice of `φ` does not matter.

Smoothness of `K(x;·)` on `R_{<𝔱(x)}` is likewise chart-wise: for every regular chart `φ`, the
chart representation `(s, p) ↦ K(x; φ(p, s))` (`RegularChart.chartValue`) is `C^∞` on
`{s ∈ openTimes φ | s < 𝔱(x)} × M'`, the part of `R_{<𝔱(x)}` covered by `φ` in the charts
`toRegularPartChart` that define the (conditional) smooth structure of Theorem 9.12(a).

## Main results

- `RegularChart.continuous_slice_of_lipschitz`,
  `RegularChart.isOpenEmbedding_slice_of_leftAccumulation`,
  `RegularChart.measurableEmbedding_slice_of_leftAccumulation`: slice maps of regular charts
  are continuous into
  `(X_t, d_t)`, and open embeddings (hence measurable embeddings) at left-accumulation times.
- `RegularChart.density_eq_of_slice_eq`: **chart independence of densities** for any measure on a
  slice; in particular for the conjugate heat densities of Theorem 9.12(d).
- `regularPartHeatKernel` (the function `K`), and for it:
  `regularPartHeatKernel_nonneg`, `comap_kernel_eq_withDensity_regularPartHeatKernel` (**the
  density identity `dν_{x;s} = K(x;·) dg_s` on `R_s`**), `contMDiffOn_regularPartHeatKernel`
  (**`K(x;·)` is smooth on `R_{<𝔱(x)}`**), `isConjugateHeatOn_regularPartHeatKernel` (it solves
  `□* K(x;·) = 0` chart-wise), and the uniqueness statement
  `eq_regularPartHeatKernel_of_comap_eq_withDensity` (any continuous density of `ν_{x;s}` in an
  admissible chart is `K`).
-/

open Set Filter MeasureTheory Topology Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

/-- In an order-connected time set without least element (a left-open interval), every time is a
left-accumulation time (`isLeftAccumulationTime_of_ordConnected`). -/
theorem isLeftAccumulationTime_of_leftOpen (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {t : ℝ} (ht : t ∈ I) : IsLeftAccumulationTime I t := by
  obtain ⟨s, hs, hst⟩ := hIl t ht
  exact isLeftAccumulationTime_of_ordConnected hI ⟨t, ht⟩ ⟨⟨s, hs⟩, hst⟩

namespace RegularChart

section SliceMaps

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Slice maps of regular charts are continuous** from `M'` to `(X_t, d_t)`: they are
`1`-Lipschitz for the Riemannian distance of `g'_t` (`edist_slice_le_riemannianEDistOf`), whose
topology is the manifold topology. -/
theorem continuous_slice_of_lipschitz (φ : F.RegularChart) (t : φ.times) :
    Continuous (φ.slice t) := by
  have : LocallyCompactSpace φ.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  let : RiemannianBundle (TangentSpace (𝓡 φ.dim) : φ.Carrier → Type _) :=
    ⟨(φ.metric t).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin φ.dim))
      (TangentSpace (𝓡 φ.dim) : φ.Carrier → Type _) :=
    ⟨(φ.metric t).inner, (φ.metric t).contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace φ.Carrier :=
    PseudoEMetricSpace.ofRiemannianMetric (𝓡 φ.dim) φ.Carrier
  have hlip : LipschitzWith 1 (φ.slice t) := fun a b => by
    rw [ENNReal.coe_one, one_mul]
    exact φ.edist_slice_le_riemannianEDistOf t a b
  exact hlip.continuous

/-- **Slice maps of regular charts are open embeddings** into `(X_t, d_t)` at a left-accumulation
time `t` of `I`. -/
theorem isOpenEmbedding_slice_of_leftAccumulation (φ : F.RegularChart) (t : φ.times)
    (ht : IsLeftAccumulationTime I t) : IsOpenEmbedding (φ.slice t) :=
  .of_continuous_injective_isOpenMap (φ.continuous_slice_of_lipschitz t) (φ.injective_slice t)
    (φ.isOpenMap_slice t.2 ht)

/-- **Slice maps of regular charts are measurable embeddings** at a left-accumulation time; so
`φ_t^* μ` is `μ(φ_t(·))` (`MeasurableEmbedding.comap_apply`). -/
theorem measurableEmbedding_slice_of_leftAccumulation (φ : F.RegularChart) (t : φ.times)
    (ht : IsLeftAccumulationTime I t) : MeasurableEmbedding (φ.slice t) := by
  have := borelSpace_borelOf φ.Carrier
  exact (φ.isOpenEmbedding_slice_of_leftAccumulation t ht).measurableEmbedding

end SliceMaps

section ChartIndependence

/-- **Chart independence of densities on a regular slice.** Let `s` be a left-accumulation time
of both chart intervals of two regular charts `φ`, `ψ`, with `φ(p, s) = ψ(q, s)`, and let `μ` be a
measure on `X_s` with continuous nonnegative densities `v`, `w` in the two charts:
`φ_s^* μ = v dg'_{φ,s}` and `ψ_s^* μ = w dg'_{ψ,s}`. Then `v(p) = w(q)`. The slice transition is
a local Riemannian isometry (local Myers–Steenrod, `exists_sliceTransition_isometry`), so it
preserves the volume measure. -/
theorem density_eq_of_slice_eq (φ ψ : F.RegularChart) {s : ℝ} (hsφ : s ∈ φ.times)
    (hsψ : s ∈ ψ.times) (hs : IsLeftAccumulationTime I s)
    (μ : Measure (F.Slice ⟨s, φ.times_subset hsφ⟩)) {v : φ.Carrier → ℝ} {w : ψ.Carrier → ℝ}
    (hv : Continuous v) (hw : Continuous w) (hv0 : ∀ y, 0 ≤ v y) (hw0 : ∀ y, 0 ≤ w y)
    (hvμ : Measure.comap (φ.slice ⟨s, hsφ⟩) μ =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
        fun y => ENNReal.ofReal (v y))
    (hwμ : Measure.comap (ψ.slice ⟨s, hsψ⟩) μ =
      (riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric s)).withDensity
        fun y => ENNReal.ofReal (w y))
    {p : φ.Carrier} {q : ψ.Carrier}
    (hpq : φ.toSpaceTime (p, ⟨s, hsφ⟩) = ψ.toSpaceTime (q, ⟨s, hsψ⟩)) : v p = w q := by
  obtain ⟨-, χ, U, hU, hpU, hχp, hχ, hdiff, hiso⟩ :=
    exists_sliceTransition_isometry φ ψ hsφ hsψ hpq
  have hslice : ∀ a ∈ U, ψ.slice ⟨s, hsψ⟩ (χ a) = φ.slice ⟨s, hsφ⟩ a := by
    intro a ha
    have h := hχ a ha
    simp only [toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] at h
    exact h.symm
  have key := RicciFlow.Geometry.Measure.eqOn_density_of_isLocalDiffeomorphOn
    (φ.metric s) (ψ.metric s) hU hdiff hiso μ
    (φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hsφ⟩ hs)
    (ψ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hsψ⟩ hs) hslice
    (ENNReal.continuous_ofReal.comp hv)
    (ENNReal.continuous_ofReal.comp hw) hvμ hwμ hpU
  simp only [Function.comp_apply, hχp] at key
  exact (ENNReal.ofReal_eq_ofReal_iff (hv0 p) (hw0 q)).1 key

end ChartIndependence

section ChartValue

variable (φ : F.RegularChart)

/-- **The chart representation** `(s, p) ↦ f(φ(p, s))` of a function `f` on space-time, extended by
`0` outside the chart interval. -/
def chartValue (f : F.SpaceTime → ℝ) (s : ℝ) (p : φ.Carrier) : ℝ :=
  open scoped Classical in
  if h : s ∈ φ.times then f (φ.toSpaceTime (p, ⟨s, h⟩)) else 0

/-- The chart representation at a time of the chart interval. -/
theorem chartValue_of_mem (f : F.SpaceTime → ℝ) {s : ℝ} (h : s ∈ φ.times) (p : φ.Carrier) :
    φ.chartValue f s p = f (φ.toSpaceTime (p, ⟨s, h⟩)) := by
  simp only [chartValue, dite_eq_left h]

end ChartValue

section KernelDensity

variable (φ : F.RegularChart)

/-- The times `s` of the chart interval with `s < T` and a later time of the chart interval
before `T`: a right-open subinterval of `I' ∩ (-∞, T)` on which Definition 9.11 (5) applies to
conjugate heat flows ending at `T`. -/
def kernelTimes (T : ℝ) : Set ℝ :=
  {s | s ∈ φ.times ∧ s < T ∧ ∃ r, r ∈ φ.times ∧ s < r ∧ r < T}

/-- `kernelTimes φ T` consists of times of the chart interval. -/
theorem kernelTimes_subset (T : ℝ) : φ.kernelTimes T ⊆ φ.times :=
  fun _ hs => hs.1

/-- `kernelTimes φ T` is an interval. -/
theorem ordConnected_kernelTimes (T : ℝ) : (φ.kernelTimes T).OrdConnected := by
  refine ⟨fun a ha b hb t ht => ⟨φ.ordConnected_times.out ha.1 hb.1 ht, ht.2.trans_lt hb.2.1, ?_⟩⟩
  obtain ⟨r, hr, hbr, hrT⟩ := hb.2.2
  exact ⟨r, hr, ht.2.trans_lt hbr, hrT⟩

/-- `kernelTimes φ T` has no greatest element (it is right-open). -/
theorem exists_gt_mem_kernelTimes (T : ℝ) :
    ∀ s ∈ φ.kernelTimes T, ∃ t ∈ φ.kernelTimes T, s < t := by
  rintro s ⟨hs, hsT, r, hr, hsr, hrT⟩
  have hm : (s + r) / 2 ∈ Icc s r := ⟨by linarith, by linarith⟩
  exact ⟨(s + r) / 2, ⟨φ.ordConnected_times.out hs hr hm, by linarith, r, hr, by linarith, hrT⟩,
    by linarith⟩

/-- A time `s < T` of the order-connected `I` at which the chart interval is a neighbourhood in
`I` (for instance `s ∈ openTimes φ`) lies in `kernelTimes φ T`, when `T ∈ I`. -/
theorem mem_kernelTimes_of_mem_nhdsWithin (hI : I.OrdConnected) {s T : ℝ}
    (hφ : φ.times ∈ 𝓝[I] s) (hs : s ∈ I) (hT : T ∈ I) (hsT : s < T) : s ∈ φ.kernelTimes T := by
  have hB : (I ∩ Iio T).OrdConnected := hI.inter ordConnected_Iio
  have hm : (s + T) / 2 ∈ Icc s T := ⟨by linarith, by linarith⟩
  obtain ⟨r, ⟨-, hrT⟩, hrφ, hsr⟩ := exists_gt_mem_of_mem_nhdsWithin hB hφ inter_subset_left
    ⟨hs, hsT⟩ ⟨hI.out hs hT hm, show (s + T) / 2 < T by linarith⟩
    (show s < (s + T) / 2 by linarith)
  exact ⟨mem_of_mem_nhdsWithin hs hφ, hsT, r, hrφ, hsr, hrT⟩

/-- **Definition 9.11 (5) for the conjugate heat kernel.** For `x ∈ 𝒳`, the conjugate heat flow
`s ↦ ν_{x;s}` pulls back by the regular chart `φ` to `v dg'` with `v ≥ 0` a classical solution of
the conjugate heat equation, at the times `kernelTimes φ 𝔱(x)`. -/
theorem exists_kernelDensity (x : F.SpaceTime) :
    ∃ v : ℝ → φ.Carrier → ℝ, (∀ s ∈ φ.kernelTimes x.time, ∀ y, 0 ≤ v s y) ∧
      (∀ (s : ℝ) (hs : s ∈ φ.kernelTimes x.time),
        Measure.comap (φ.slice ⟨s, hs.1⟩)
            (F.kernel ⟨s, φ.times_subset hs.1⟩ x.time hs.2.1.le x.point) =
          (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
            fun y => ENNReal.ofReal (v s y)) ∧
      ∀ c ∈ φ.kernelTimes x.time, ∀ d ∈ φ.kernelTimes x.time, c ≤ d →
        IsConjugateHeatOn φ.metric c d v := by
  have hJ := φ.kernelTimes_subset x.time
  obtain ⟨v, hv0, hvμ, hveq⟩ := φ.conjugate (φ.kernelTimes x.time) hJ
    (φ.ordConnected_kernelTimes x.time) (φ.exists_gt_mem_kernelTimes x.time)
    (kernelFlowFrom F x.time x.point (hJ.trans φ.times_subset) fun _ hs => hs.2.1.le)
  exact ⟨v, hv0, fun s hs => hvμ s hs, hveq⟩

/-- **The density of the conjugate heat kernel in a regular chart**: the density `v` of
`exists_kernelDensity`, with `φ_s^* ν_{x;s} = v_s dg'_s` at the times `kernelTimes φ 𝔱(x)`. -/
def kernelDensity (x : F.SpaceTime) : ℝ → φ.Carrier → ℝ :=
  Classical.choose (φ.exists_kernelDensity x)

/-- The kernel density is nonnegative at the times `kernelTimes φ 𝔱(x)`. -/
theorem kernelDensity_nonneg (x : F.SpaceTime) {s : ℝ} (hs : s ∈ φ.kernelTimes x.time)
    (y : φ.Carrier) : 0 ≤ φ.kernelDensity x s y :=
  (Classical.choose_spec (φ.exists_kernelDensity x)).1 s hs y

/-- The kernel density is a density of `φ_s^* ν_{x;s}` at the times `kernelTimes φ 𝔱(x)`. -/
theorem comap_kernel_eq_withDensity_kernelDensity (x : F.SpaceTime) {s : ℝ}
    (hs : s ∈ φ.kernelTimes x.time) :
    Measure.comap (φ.slice ⟨s, hs.1⟩)
        (F.kernel ⟨s, φ.times_subset hs.1⟩ x.time hs.2.1.le x.point) =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
        fun y => ENNReal.ofReal (φ.kernelDensity x s y) :=
  (Classical.choose_spec (φ.exists_kernelDensity x)).2.1 s hs

/-- The kernel density solves the conjugate heat equation classically on every closed
subinterval of `kernelTimes φ 𝔱(x)`. -/
theorem isConjugateHeatOn_kernelDensity (x : F.SpaceTime) {c d : ℝ}
    (hc : c ∈ φ.kernelTimes x.time) (hd : d ∈ φ.kernelTimes x.time) (hcd : c ≤ d) :
    IsConjugateHeatOn φ.metric c d (φ.kernelDensity x) :=
  (Classical.choose_spec (φ.exists_kernelDensity x)).2.2 c hc d hd hcd

/-- Each time slice of the kernel density is continuous (indeed smooth) on `M'`. -/
theorem continuous_kernelDensity (x : F.SpaceTime) {s : ℝ} (hs : s ∈ φ.kernelTimes x.time) :
    Continuous (φ.kernelDensity x s) :=
  ((φ.isConjugateHeatOn_kernelDensity x hs hs le_rfl).sliceSmooth s
    ⟨le_rfl, le_rfl⟩).continuous

/-- **Chart independence of the kernel densities.** At a left-accumulation time `s` of `I`, if
`φ(p, s) = ψ(q, s)` then the kernel densities of `ν_{x;s}` read in `φ` at `p` and in `ψ` at `q`
agree. -/
theorem kernelDensity_eq_of_toSpaceTime_eq (ψ : F.RegularChart) (x : F.SpaceTime) {s : ℝ}
    (hsφ : s ∈ φ.kernelTimes x.time) (hsψ : s ∈ ψ.kernelTimes x.time)
    (hs : IsLeftAccumulationTime I s) {p : φ.Carrier} {q : ψ.Carrier}
    (hpq : φ.toSpaceTime (p, ⟨s, hsφ.1⟩) = ψ.toSpaceTime (q, ⟨s, hsψ.1⟩)) :
    φ.kernelDensity x s p = ψ.kernelDensity x s q :=
  density_eq_of_slice_eq φ ψ hsφ.1 hsψ.1 hs _ (φ.continuous_kernelDensity x hsφ)
    (ψ.continuous_kernelDensity x hsψ) (φ.kernelDensity_nonneg x hsφ)
    (ψ.kernelDensity_nonneg x hsψ) (φ.comap_kernel_eq_withDensity_kernelDensity x hsφ)
    (ψ.comap_kernel_eq_withDensity_kernelDensity x hsψ) hpq

end KernelDensity

end RegularChart

section HeatKernel

variable (F) in
/-- **The heat kernel `K` on the regular part** (journal Theorem 9.12(f), Definition 9.14). At
`y ∈ R` with `𝔱(y) < 𝔱(x)`: the kernel density of `ν_{x;𝔱(y)}` at `y`, read in a chosen regular
chart `φ` witnessing `y ∈ R` (Definition 9.11), `φ(p, 𝔱(y)) = y`. Elsewhere `0`. The choice of the
chart does not matter (`RegularChart.kernelDensity_eq_of_toSpaceTime_eq`). -/
def regularPartHeatKernel (x y : F.SpaceTime) : ℝ :=
  open scoped Classical in
  if h : F.IsRegularPoint y ∧ (y.time : ℝ) < x.time then
    (Classical.choose h.1).kernelDensity x
      (Classical.choose (Classical.choose_spec h.1).2).2
      (Classical.choose (Classical.choose_spec h.1).2).1
  else 0

/-- Outside the domain `{y ∈ R, 𝔱(y) < 𝔱(x)}` the heat kernel is `0`. -/
theorem regularPartHeatKernel_of_not_mem {x y : F.SpaceTime}
    (h : ¬ (y ∈ F.regularPart ∧ (y.time : ℝ) < x.time)) : F.regularPartHeatKernel x y = 0 := by
  unfold regularPartHeatKernel
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- **The heat kernel in an arbitrary chart.** For every regular chart `φ` and every time
`s ∈ openTimes φ` with `s < 𝔱(x)`, `K(x; φ(p, s))` is the kernel density of `ν_{x;s}` read in
`φ`. -/
theorem regularPartHeatKernel_toSpaceTime_eq (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (x : F.SpaceTime) {s : ℝ}
    (hs : s ∈ φ.openTimes) (hsx : s < x.time) (p : φ.Carrier) :
    F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨s, hs.1⟩)) = φ.kernelDensity x s p := by
  set y := φ.toSpaceTime (p, ⟨s, hs.1⟩) with hydef
  have hyreg : F.IsRegularPoint y := φ.isRegularPoint (p, ⟨s, hs.1⟩) hs.2
  have hyt : (y.time : ℝ) = s := rfl
  have h : F.IsRegularPoint y ∧ (y.time : ℝ) < x.time := ⟨hyreg, hsx⟩
  have hsI : s ∈ I := φ.times_subset hs.1
  have hacc := isLeftAccumulationTime_of_leftOpen hI hIl hsI
  have hxI : (x.time : ℝ) ∈ I := x.time.2
  rw [regularPartHeatKernel, dite_eq_left h]
  set ψ := Classical.choose h.1 with hψdef
  have hψ := Classical.choose_spec h.1
  set q := Classical.choose hψ.2 with hqdef
  have hq : ψ.toSpaceTime q = y := Classical.choose_spec hψ.2
  have hq2 : (q.2 : ℝ) = s := (congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hq).trans hyt
  have hsψ : s ∈ ψ.kernelTimes x.time :=
    ψ.mem_kernelTimes_of_mem_nhdsWithin hI (hyt ▸ hψ.1) hsI hxI hsx
  have hsφ : s ∈ φ.kernelTimes x.time :=
    φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2 hsI hxI hsx
  have hq' : q = (q.1, ⟨s, hsψ.1⟩) := Prod.ext rfl (Subtype.ext hq2)
  have key := ψ.kernelDensity_eq_of_toSpaceTime_eq φ x hsψ hsφ hacc (p := q.1) (q := p)
    (by rw [← hq', hq])
  rw [← key]
  exact congrArg (fun r => ψ.kernelDensity x r q.1) hq2

/-- **The heat kernel is nonnegative** on its domain `{y ∈ R, 𝔱(y) < 𝔱(x)}`. -/
theorem regularPartHeatKernel_nonneg (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {x y : F.SpaceTime} (hy : y ∈ F.regularPart) (hyx : (y.time : ℝ) < x.time) :
    0 ≤ F.regularPartHeatKernel x y := by
  obtain ⟨φ, hφ, ⟨p, s⟩, rfl⟩ := hy
  rw [regularPartHeatKernel_toSpaceTime_eq hI hIl φ x ⟨s.2, hφ⟩ hyx p]
  exact φ.kernelDensity_nonneg x (φ.mem_kernelTimes_of_mem_nhdsWithin hI hφ
    (φ.times_subset s.2) x.time.2 hyx) p

/-- The chart representation of `K(x;·)` is the kernel density of `φ` at the times
`openTimes φ ∩ (-∞, 𝔱(x))`. -/
theorem chartValue_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (x : F.SpaceTime) {s : ℝ}
    (hs : s ∈ φ.openTimes) (hsx : s < x.time) (p : φ.Carrier) :
    φ.chartValue (F.regularPartHeatKernel x) s p = φ.kernelDensity x s p := by
  rw [φ.chartValue_of_mem _ hs.1]
  exact regularPartHeatKernel_toSpaceTime_eq hI hIl φ x hs hsx p

/-- **Journal Theorem 9.12(f): `dν_{x;s} = K(x;·) dg_s` on `R_s`**, chart-wise. For every regular
chart `φ`, every time `s ∈ openTimes φ` (so that `φ_s(M') ⊆ R_s`) and every `x ∈ 𝒳` with
`s < 𝔱(x)`: `φ_s^* ν_{x;s} = K(x; φ_s(·)) dg'_s`. -/
theorem comap_kernel_eq_withDensity_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (x : F.SpaceTime) {s : ℝ}
    (hs : s ∈ φ.openTimes) (hsx : s < x.time) :
    Measure.comap (φ.slice ⟨s, hs.1⟩)
        (F.kernel ⟨s, φ.times_subset hs.1⟩ x.time hsx.le x.point) =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
        fun p => ENNReal.ofReal (F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨s, hs.1⟩))) := by
  have hsφ : s ∈ φ.kernelTimes x.time :=
    φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2 (φ.times_subset hs.1) x.time.2 hsx
  rw [φ.comap_kernel_eq_withDensity_kernelDensity x hsφ]
  congr 1
  funext p
  rw [regularPartHeatKernel_toSpaceTime_eq hI hIl φ x hs hsx p]

/-- The times `openTimes φ ∩ (-∞, 𝔱(x))` form an open set of reals when `I` is a left-open
interval. -/
theorem isOpen_openTimes_inter_Iio (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (T : ℝ) (hT : T ∈ I) : IsOpen {s | s ∈ φ.openTimes ∧ s < T} := by
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨hs, hsT⟩
  have hsI : s ∈ I := φ.times_subset hs.1
  obtain ⟨r, hr, hrs⟩ := hIl s hsI
  -- `(r, T) ⊆ I`, so neighbourhoods within `I` of `s` are neighbourhoods in `ℝ`
  have hIoo : Ioo r T ⊆ I := fun z hz => hI.out hr hT ⟨hz.1.le, hz.2.le⟩
  have hnhds : 𝓝[I] s = 𝓝 s := nhdsWithin_eq_nhds.2 (mem_of_superset (Ioo_mem_nhds hrs hsT) hIoo)
  have h1 : φ.openTimes ∈ 𝓝 s := hnhds ▸ φ.openTimes_mem_nhdsWithin s hs
  filter_upwards [h1, Iio_mem_nhds hsT] with z hz hzT
  exact ⟨hz, hzT⟩

/-- Every time of `openTimes φ ∩ (-∞, 𝔱(x))` lies strictly inside a closed subinterval of
`kernelTimes φ 𝔱(x)`. -/
theorem exists_kernelTimes_mem_Ioo (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (x : F.SpaceTime) {s : ℝ} (hs : s ∈ φ.openTimes) (hsx : s < x.time) :
    ∃ c d, c ∈ φ.kernelTimes x.time ∧ d ∈ φ.kernelTimes x.time ∧ c < s ∧ s < d := by
  have hO := isOpen_openTimes_inter_Iio hI hIl φ x.time x.time.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO s ⟨hs, hsx⟩
  have hmem : ∀ z, |z - s| < ε → z ∈ φ.kernelTimes x.time := fun z hz => by
    have hz' : z ∈ {s | s ∈ φ.openTimes ∧ s < x.time} :=
      hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hz)
    exact φ.mem_kernelTimes_of_mem_nhdsWithin hI hz'.1.2 (φ.times_subset hz'.1.1) x.time.2 hz'.2
  refine ⟨s - ε / 2, s + ε / 2, hmem _ ?_, hmem _ ?_, by linarith, by linarith⟩
  · rw [show s - ε / 2 - s = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  · rw [show s + ε / 2 - s = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith

/-- **Journal Theorem 9.12(f): `K(x;·)` is smooth on `R_{<𝔱(x)}`**, chart-wise. For every regular
chart `φ`, the chart representation `(s, p) ↦ K(x; φ(p, s))` is `C^∞` on
`{s ∈ openTimes φ | s < 𝔱(x)} × M'`. -/
theorem contMDiffOn_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (x : F.SpaceTime) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × φ.Carrier => φ.chartValue (F.regularPartHeatKernel x) q.1 q.2)
      ({s | s ∈ φ.openTimes ∧ s < x.time} ×ˢ univ) := by
  have hO := isOpen_openTimes_inter_Iio hI hIl φ x.time x.time.2
  rintro ⟨s, p⟩ ⟨⟨hs, hsx⟩, -⟩
  obtain ⟨c, d, hc, hd, hcs, hsd⟩ := exists_kernelTimes_mem_Ioo hI hIl φ x hs hsx
  have hsm := (φ.isConjugateHeatOn_kernelDensity x hc hd (hcs.trans hsd).le).jointSmooth
  have hW : (Ioo c d ×ˢ univ ∩ {s | s ∈ φ.openTimes ∧ s < x.time} ×ˢ univ :
      Set (ℝ × φ.Carrier)) ∈ 𝓝 (s, p) :=
    inter_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hcs, hsd⟩, trivial⟩)
      ((hO.prod isOpen_univ).mem_nhds ⟨⟨hs, hsx⟩, trivial⟩)
  have hev : (fun q : ℝ × φ.Carrier => φ.chartValue (F.regularPartHeatKernel x) q.1 q.2)
      =ᶠ[𝓝 (s, p)] fun q => φ.kernelDensity x q.1 q.2 :=
    Filter.eventually_of_mem hW fun q hq =>
      chartValue_regularPartHeatKernel hI hIl φ x hq.2.1.1 hq.2.1.2 q.2
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × φ.Carrier => φ.kernelDensity x q.1 q.2) (s, p) :=
    hsm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hcs, hsd⟩, trivial⟩)
  exact (hat.congr_of_eventuallyEq hev).contMDiffWithinAt

/-- **`□* K(x;·) = 0` on `R_{<𝔱(x)}`**, chart-wise (journal Theorem 9.12(d) for the conjugate heat
kernel). For every regular chart `φ` and every `[c, d] ⊆ openTimes φ ∩ (-∞, 𝔱(x))`, the chart
representation of `K(x;·)` solves the conjugate heat equation of `g'` classically on `[c, d]`
(`IsConjugateHeatOn`, which is `□* v = 0` for a Ricci flow,
`IsRicciFlowOn.isConjugateHeatOn_iff`). -/
theorem isConjugateHeatOn_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (x : F.SpaceTime) {c d : ℝ}
    (hc : c ∈ φ.openTimes) (hd : d ∈ φ.openTimes) (hdx : d < x.time) (hcd : c ≤ d) :
    IsConjugateHeatOn φ.metric c d (φ.chartValue (F.regularPartHeatKernel x)) := by
  have hcx : c < x.time := hcd.trans_lt hdx
  have hcK := φ.mem_kernelTimes_of_mem_nhdsWithin hI hc.2 (φ.times_subset hc.1) x.time.2 hcx
  have hdK := φ.mem_kernelTimes_of_mem_nhdsWithin hI hd.2 (φ.times_subset hd.1) x.time.2 hdx
  refine (φ.isConjugateHeatOn_kernelDensity x hcK hdK hcd).congr fun t ht => ?_
  have htO : t ∈ φ.openTimes := φ.ordConnected_openTimes.out hc hd ht
  funext p
  exact (chartValue_regularPartHeatKernel hI hIl φ x htO (ht.2.trans_lt hdx) p).symm

/-- **Uniqueness of the heat kernel.** In an admissible chart `φ` at `s < 𝔱(x)`, any continuous
nonnegative density `w` of `φ_s^* ν_{x;s}` is `K(x; φ_s(·))`. In particular every function with the
density identity and continuous chart representations agrees with `regularPartHeatKernel` on its
domain: journal Definition 9.14 ("the function `K`") is well posed. -/
theorem eq_regularPartHeatKernel_of_comap_eq_withDensity (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (x : F.SpaceTime) {s : ℝ}
    (hs : s ∈ φ.openTimes) (hsx : s < x.time) {w : φ.Carrier → ℝ} (hw : Continuous w)
    (hw0 : ∀ p, 0 ≤ w p)
    (hwμ : Measure.comap (φ.slice ⟨s, hs.1⟩)
        (F.kernel ⟨s, φ.times_subset hs.1⟩ x.time hsx.le x.point) =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
        fun p => ENNReal.ofReal (w p)) (p : φ.Carrier) :
    w p = F.regularPartHeatKernel x (φ.toSpaceTime (p, ⟨s, hs.1⟩)) := by
  have hsφ : s ∈ φ.kernelTimes x.time :=
    φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2 (φ.times_subset hs.1) x.time.2 hsx
  rw [regularPartHeatKernel_toSpaceTime_eq hI hIl φ x hs hsx p]
  exact RegularChart.density_eq_of_slice_eq φ φ hs.1 hs.1
    (isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset hs.1)) _ hw
    (φ.continuous_kernelDensity x hsφ) hw0 (φ.kernelDensity_nonneg x hsφ) hwμ
    (φ.comap_kernel_eq_withDensity_kernelDensity x hsφ) rfl

end HeatKernel

end Bamler.MetricFlow

end
