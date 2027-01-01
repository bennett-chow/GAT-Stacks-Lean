/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.BlowUpChart
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeed
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBCutoff
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonPacking

/-!
# Lemma 9.19(b), first step: the backward kernel cannot leave a regular neighbourhood

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.19
(`Lem_HK_regular_weak`, TeX l.5193–5332), assertion (b), the first goal of its proof (TeX
l.5258–5317): if `x(t₁)` is an `H`-center of `y ∈ X_{t₂}` and `t₂ - t₁ ≤ c r²`, then `y` lies in
the regular neighbourhood of `x`. Blueprint bp919, checkpoint CP4, nodes W1, BB1–BB4 (with P1 from
`ChartComparisonPacking` and W0 from `RegularPartKernelSpeedBCutoff`).

## Statement (chart form)

`RegularChart.exists_riemannianEDistOf_lt_slice_eq_of_isHCenter`: for `n ≥ 1` and `H` there is
`c = c(H, n) > 0` such that for every `H`-concentrated, almost always intrinsic metric flow over
an interval `I`, every regular chart `φ` of dimension `n`, chart times `t₁ < t₂`, `r > 0` with
`t₂ - t₁ ≤ c r²`, the closure of `B_{g'_{t₂}}(p, r)` compact, `|Rm| ≤ r⁻²` on
`P(p; r, -(t₂ - t₁))`, and **chart balls agreeing at `t₁` around `p` up to radius `r/2`**
(`RegularChart.ChartBallsAgreeAt`, the extra hypothesis of the lemma in chart form): if
`x(t₁) = φ_{t₁}(p)` is an `H`-center of `y ∈ X_{t₂}`, then `y = φ_{t₂}(q)` with
`d_{g'_{t₂}}(p, q) < r/16`. The statement is unconditional, as Claim 9.19.1 is (its pairing is the
integration lead's `RegularChart.antitoneOn_integral_mul_of_locallyLipschitz`, IC-47, fed by the
chart-Lipschitz barrier, IC-44).

## Proof (the paper's, with the scales `ρ = r/16`)

Write `μ_t = ν_{y;t}` and `v` for its chart density (Theorem 9.12(d)). Suppose `y` is not of this
form.
* **BB1.** By the agreement of chart balls at `t₁` and Claim 9.19.1,
  `φ_{t₁}(B_{g'_{t₁}}(p, c₀ρ)) = B(x(t₁), c₀ρ)`, whose complement has `μ_{t₁}`-mass
  `≤ ε := H (t₂ - t₁)/(c₀ρ)²` (Chebyshev at the `H`-center, correction C1).
* **BB2.** For `z` in the annulus `A = {ρ/4 ≤ d_{g'_{t₂}}(p, ·) < ρ/2}`, Claim 9.19.1 gives
  `c₁ μ_t(φ_t(B_{g'_t}(z, c₁ρ))) ≤ μ_{t₁}(φ_{t₁}(B_{g'_{t₁}}(z, c₀ρ))) ≤ ε`, the last ball being
  disjoint from `B_{g'_{t₁}}(p, c₀ρ)` (both lie in `ρ/10`-balls of `g'_{t₂}`). The packing cover
  P1 covers `A` at each time `t` by `≤ N₀ = (30/c₁)ⁿ` such balls, so `μ_t(φ_t(A)) ≤ N₀ ε / c₁`.
* **W1.** For the time-independent cutoff `w` (W0 at scale `ρ`: `w = 1` on `B(p, ρ/4)`,
  `supp w ⊆ B(p, ρ/2)`, `|Δ_{g'_s} w| ≤ C/ρ²`, `Δ w ≠ 0` only on `A`),
  `d/ds ∫ w v_s dg'_s = -∫ Δ_{g'_s} w v_s dg'_s ≥ -(C/ρ²) N₀ ε / c₁` (the local pairing P of the
  integration lead, no K), so `∫ w dμ_{t₁} ≤ ∫ w dμ_s + (t₂ - t₁)(C/ρ²) N₀ ε / c₁`.
* **BB3.** At intrinsic times `s ↗ t₂` the `H`-centers `y*_s` of `y` eventually avoid
  `φ_s(B̄_{g'_{t₂}}(p, 3ρ/5))` (they converge to `y` in the natural topology, and compact chart
  images are closed); the chart intrinsic step at `s` and the containment of Claim 9.19.1 then
  keep `φ_s(B_{g'_{t₂}}(p, ρ/2))` outside `B(y*_s, c₀ρ)`, of mass `≤ H (t₂ - s)/(c₀ρ)² → 0`. No
  distance-distortion estimate is needed here (finding F3 is avoided).
* **BB4.** `1 - ε ≤ ∫ w dμ_{t₁} ≤ o(1) + (t₂ - t₁)(C/ρ²) N₀ ε / c₁`, impossible for `c` small.

## Further results

* `RegularChart.isClosed_image_toSpaceTime`: compact sets of a chart domain have closed images in
  space-time (the natural topology is `R₁`).
* `RegularChart.eventually_forall_slice_ne_of_isHCenter_of_subset_times`: S5(ii) for any slab of
  chart times (not only of `openTimes`).
* `RegularChart.integral_mul_le_integral_mul_add`: the pairing estimate W1.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

section Topology

/-- **Compact sets of a chart domain have closed images in space-time.** In the `R₁` natural
topology the closure of a compact set is the union of the inseparability classes of its points,
and a point of the open chart image is inseparable only from itself. -/
theorem RegularChart.isClosed_image_toSpaceTime (φ : F.RegularChart)
    {C : Set (φ.Carrier × φ.times)} (hC : IsCompact C) : IsClosed (φ.toSpaceTime '' C) := by
  have hK := hC.image φ.isOpenEmbedding_toSpaceTime.continuous
  refine isClosed_of_closure_subset ?_
  rw [hK.closure_eq_biUnion_inseparable]
  refine iUnion₂_subset fun x hx y hxy => ?_
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := (hxy.mem_open_iff φ.isOpen_range_toSpaceTime).1 ⟨p, rfl⟩
  rw [← (φ.isOpenEmbedding_toSpaceTime.isInducing.inseparable_iff.1 hxy).eq]
  exact ⟨p, hp, rfl⟩

/-- **`H`-centers avoid compact chart sets (S5(ii), any slab of chart times).** Let
`[a, b] ⊆ I'` be chart times, `K ⊆ M'` compact, and `y ∈ X_t` not of the form `φ_t(q)`, `q ∈ K`,
if `t ∈ [a, b]`. Let `z_i ∈ X_{s_i}` be `H`-centers of `y` at times `s_i ≤ t` with `s_i → t`.
Then eventually `z_i ≠ φ_{s_i}(q)` for all `q ∈ K` whenever `s_i ∈ [a, b]`. -/
theorem RegularChart.eventually_forall_slice_ne_of_isHCenter_of_subset_times
    (φ : F.RegularChart) {K : Set φ.Carrier} (hK : IsCompact K) {a b : ℝ}
    (hab : Icc a b ⊆ φ.times) {H : ℝ≥0} {t : I} {y : F.Slice t}
    (hy : ∀ (ht : (t : ℝ) ∈ Icc a b), ∀ q ∈ K, φ.slice ⟨t, hab ht⟩ q ≠ y) {α : Type*}
    {l : Filter α} {s : α → I} (hs : ∀ i, s i ≤ t)
    (hlim : Tendsto (fun i => (s i : ℝ)) l (𝓝 t)) {z : ∀ i, F.Slice (s i)}
    (hz : ∀ i, F.IsHCenter H (s i) t (hs i) y (z i)) :
    ∀ᶠ i in l, ∀ (hi : (s i : ℝ) ∈ Icc a b), ∀ q ∈ K, φ.slice ⟨s i, hab hi⟩ q ≠ z i := by
  set Ts : Set φ.times := (↑) ⁻¹' Icc a b with hTs
  have hTc : IsCompact Ts := by
    rw [hTs, Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun r hr => hab hr]
    exact isCompact_Icc
  have hC : IsClosed (φ.toSpaceTime '' (K ×ˢ Ts)) := φ.isClosed_image_toSpaceTime (hK.prod hTc)
  have hyC : (⟨t, y⟩ : F.SpaceTime) ∉ φ.toSpaceTime '' (K ×ˢ Ts) := by
    rintro ⟨⟨q, r⟩, ⟨hq, hr⟩, h⟩
    have hrt : (r : ℝ) = t := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) h
    have htab : (t : ℝ) ∈ Icc a b := hrt ▸ hr
    have hreq : r = ⟨t, hab htab⟩ := Subtype.ext hrt
    subst hreq
    exact hy htab q hq
      (φ.eq_slice_of_toSpaceTime_eq (p := (q, ⟨t, hab htab⟩)) (t := ⟨t, hab htab⟩)
        (y := y) h).2
  filter_upwards [F.tendsto_of_isHCenter (fun i => ⟨s i, z i⟩) l ⟨t, y⟩ H hs hlim hz
    (hC.isOpen_compl.mem_nhds hyC)] with i hi hiab q hq hqz
  refine hi ⟨(q, ⟨s i, hab hiab⟩), ⟨hq, hiab⟩, ?_⟩
  change φ.toSpaceTime (q, ⟨s i, hab hiab⟩) = ⟨s i, z i⟩
  rw [← hqz]
  rfl

end Topology

section Pairing

/-- **The pairing estimate (node W1).** Let `φ` be a regular chart, `a < b` chart times, `w` a
smooth time-independent function with compact support, and `v` a classical solution of
`□* v = 0` on `[a, b]`. If `∫ Δ_{g'_s} w v_s dg'_s ≤ B` for every `s ∈ (a, b)`, then
`∫ w v_a dg'_a ≤ ∫ w v_b dg'_b + (b - a) B`. Proof: `d/ds ∫ w v_s dg'_s = -∫ Δ_{g'_s} w v_s dg'_s`
(the local pairing P, `hasDerivAt_integral_mul_of_isConjugateHeatOn`; no K) and the mean value
theorem. -/
theorem RegularChart.integral_mul_le_integral_mul_add (φ : F.RegularChart) {a b : ℝ}
    (hab : a < b) (ha : a ∈ φ.times) (hb : b ∈ φ.times) {w : φ.Carrier → ℝ}
    (hw : ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ w) (hwc : HasCompactSupport w)
    {v : ℝ → φ.Carrier → ℝ} (hv : IsConjugateHeatOn φ.metric a b v) {B : ℝ}
    (hB : ∀ s ∈ Ioo a b, ∫ x, laplacian (Geometry.Connection.LeviCivita (φ.metric s))
        (φ.metric s) w x * v s x ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) ≤
      B) :
    ∫ x, w x * v a x ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric a) ≤
      ∫ x, w x * v b x ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric b) +
        (b - a) * B := by
  have hg := (φ.isRicciFlowOn.locallySmooth a ha b hb hab.le).metricFamilySmoothOn hab.le
  set P : ℝ → ℝ := fun s =>
    ∫ x, w x * v s x ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) with hP
  have hzero : ∀ s : ℝ, ∀ x ∉ tsupport w, (fun _ : ℝ => w) s x = 0 := fun _ x hx =>
    image_eq_zero_of_notMem_tsupport hx
  have hcont : ContinuousOn P (Icc a b) :=
    continuousOn_integral_mul_of_compact_support hab.le hg hwc
      (u := fun _ => w) (hw.continuous.comp continuous_snd).continuousOn hv.jointCont
      fun s _ x hx => hzero s x hx
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt P
      (-∫ x, laplacian (Geometry.Connection.LeviCivita (φ.metric s)) (φ.metric s) w x * v s x
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)) s := by
    intro s hs
    have h := hasDerivAt_integral_mul_of_isConjugateHeatOn hab.le hg hwc
      (u := fun _ => w) ((hw.comp contMDiff_snd).contMDiffOn.of_le (by simp))
      (fun _ _ => hw) (fun s _ x hx => hzero s x hx) hv hs
    refine h.congr_deriv ?_
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [DifferentialGeometry.Analysis.Parabolic.heatOperator, deriv_const', zero_sub,
      neg_mul]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope P _ hab hcont hderiv
  have hBξ := hB ξ hξ
  have h1 := hslope.symm
  rw [div_eq_iff (sub_pos.2 hab).ne'] at h1
  change P a ≤ P b + (b - a) * B
  nlinarith [sub_pos.2 hab]

end Pairing

section Helpers

variable (φ : F.RegularChart)

/-- **The pairing is at most a mass.** At a left-accumulation chart time `t`, if
`φ_t^* ν = v dg'_t` with `v ≥ 0`, `w ≤ 1` and `w` vanishes off a Borel set `B`, then
`∫ w v dg'_t ≤ ν(φ_t(B))`. -/
theorem RegularChart.lintegral_ofReal_mul_le_measure_image {t : ℝ} (ht : t ∈ φ.times)
    (hacc : IsLeftAccumulationTime I t) {ν : Measure (F.Slice ⟨t, φ.times_subset ht⟩)}
    {v : φ.Carrier → ℝ}
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
        fun z => ENNReal.ofReal (v z))
    (hv0 : ∀ z, 0 ≤ v z) {w : φ.Carrier → ℝ} (hw1 : ∀ z, w z ≤ 1) {B : Set φ.Carrier}
    (hB : MeasurableSet B) (hwB : ∀ z, w z ≠ 0 → z ∈ B) :
    ∫⁻ z, ENNReal.ofReal (w z * v z)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) ≤
      ν (φ.slice ⟨t, ht⟩ '' B) := by
  rw [RegularChart.measure_image_slice ht hacc hν hB, ← lintegral_indicator hB]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hv0 z) (hw1 z))
  · rw [indicator_of_notMem hz]
    have hw0 : w z = 0 := by
      by_contra h
      exact hz (hwB z h)
    simp [hw0]

/-- **A mass is at most the pairing.** At a left-accumulation chart time `t`, if
`φ_t^* ν = v dg'_t` and `w = 1` on a Borel set `B`, then `ν(φ_t(B)) ≤ ∫ w v dg'_t`. -/
theorem RegularChart.measure_image_le_lintegral_ofReal_mul {t : ℝ} (ht : t ∈ φ.times)
    (hacc : IsLeftAccumulationTime I t) {ν : Measure (F.Slice ⟨t, φ.times_subset ht⟩)}
    {v : φ.Carrier → ℝ}
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
        fun z => ENNReal.ofReal (v z))
    {w : φ.Carrier → ℝ} {B : Set φ.Carrier} (hB : MeasurableSet B) (hwB : ∀ z ∈ B, w z = 1) :
    ν (φ.slice ⟨t, ht⟩ '' B) ≤
      ∫⁻ z, ENNReal.ofReal (w z * v z)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  rw [RegularChart.measure_image_slice ht hacc hν hB, ← lintegral_indicator hB]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz, hwB z hz, one_mul]
  · rw [indicator_of_notMem hz]
    exact zero_le

/-- **The Laplacian term of the pairing is bounded by the mass where it lives.** At a
left-accumulation chart time `t`, if `φ_t^* ν = v dg'_t` with `v ≥ 0` continuous,
`|Δ_{g'_t} w| ≤ C`, and `Δ_{g'_t} w` vanishes off a Borel set `A` with `ν(φ_t(A)) < ∞`, then
`∫ Δ_{g'_t} w v dg'_t ≤ C ν(φ_t(A))`. -/
theorem RegularChart.integral_laplacian_mul_le {t : ℝ} (ht : t ∈ φ.times)
    (hacc : IsLeftAccumulationTime I t) {ν : Measure (F.Slice ⟨t, φ.times_subset ht⟩)}
    {v : φ.Carrier → ℝ}
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
        fun z => ENNReal.ofReal (v z))
    (hv0 : ∀ z, 0 ≤ v z) (hvc : Continuous v) {w : φ.Carrier → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hwC : ∀ z, |laplacian (Geometry.Connection.LeviCivita (φ.metric t)) (φ.metric t) w z| ≤ C)
    {A : Set φ.Carrier} (hA : MeasurableSet A)
    (hwA : ∀ z, laplacian (Geometry.Connection.LeviCivita (φ.metric t)) (φ.metric t) w z ≠ 0 →
      z ∈ A)
    (hfin : ν (φ.slice ⟨t, ht⟩ '' A) ≠ ⊤) :
    ∫ z, laplacian (Geometry.Connection.LeviCivita (φ.metric t)) (φ.metric t) w z * v z
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) ≤
      (ENNReal.ofReal C * ν (φ.slice ⟨t, ht⟩ '' A)).toReal := by
  have := borelSpace_borelOf φ.Carrier
  set L := fun z => laplacian (Geometry.Connection.LeviCivita (φ.metric t)) (φ.metric t) w z
  have hpt : ∀ z, ENNReal.ofReal ‖L z * v z‖ ≤
      ENNReal.ofReal C * A.indicator (fun z => ENNReal.ofReal (v z)) z := by
    intro z
    by_cases hLz : L z = 0
    · rw [hLz, zero_mul, norm_zero, ENNReal.ofReal_zero]
      exact zero_le
    rw [indicator_of_mem (hwA z hLz), ← ENNReal.ofReal_mul hC, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hv0 z)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hwC z) (hv0 z))
  calc ∫ z, L z * v z ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)
      ≤ ‖∫ z, L z * v z ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)‖ :=
        Real.le_norm_self _
    _ ≤ (∫⁻ z, ENNReal.ofReal ‖L z * v z‖
          ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).toReal :=
        norm_integral_le_lintegral_norm _
    _ ≤ (ENNReal.ofReal C * ν (φ.slice ⟨t, ht⟩ '' A)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ?_
        rw [RegularChart.measure_image_slice ht hacc hν hA, ← lintegral_indicator hA,
          ← lintegral_const_mul _ (hvc.measurable.ennreal_ofReal.indicator hA)]
        exact lintegral_mono hpt

/-- **Agreeing chart balls at an initial time carry the Chebyshev mass.** Let chart balls agree
at `t₁` around `p` up to radius `R`, `B_{g'_{t₁}}(p, σ)`, `σ ≤ R`, lie in a compact set, and
`φ_{t₁}(p)` be an `H`-center of `y ∈ X_{t₂}`. Then the complement of `φ_{t₁}(B_{g'_{t₁}}(p, σ))`
has `ν_{y;t₁}`-mass at most `H (t₂ - t₁) / σ²`. -/
theorem RegularChart.kernel_compl_image_le_of_chartBallsAgreeAt {H : ℝ≥0} {t₁ t₂ : I}
    (h₁₂ : t₁ ≤ t₂) (h₁ : (t₁ : ℝ) ∈ φ.times) {p : φ.Carrier} {R σ : ℝ} (hσ : 0 < σ)
    (hσR : σ ≤ R) (hagree : φ.ChartBallsAgreeAt p t₁ R) {K : Set φ.Carrier} (hK : IsCompact K)
    (hball : riemannianBallOf (φ.metric t₁) p σ ⊆ K) {y : F.Slice t₂}
    (hy : F.IsHCenter H t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ p)) :
    F.kernel t₁ t₂ h₁₂ y (φ.slice ⟨t₁, h₁⟩ '' riemannianBallOf (φ.metric t₁) p σ)ᶜ ≤
      ENNReal.ofReal ((H : ℝ) * ((t₂ : ℝ) - t₁) / σ ^ 2) := by
  rw [hagree.image_riemannianBallOf h₁ hσR hK hball]
  refine (kernel_compl_ball_le_of_isHCenter F t₁ t₂ h₁₂ hy hσ).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow hσ.le, ENNReal.ofReal_div_of_pos (by positivity)]

/-- **The chart image of a ball avoids the `c₀ρ`-ball around a far point (node BB3).** Let `X` be
intrinsic at a chart time `s` (`φ` of positive dimension), the closure of `B_{g'_t}(p, ρ)` compact,
and suppose that for `q ∈ B_{g'_t}(p, ρ/2)` the ball `B_{g'_s}(q, c₀ρ)` lies in
`B_{g'_t}(q, ρ/10)` (the containment of Claim 9.19.1). If `z ∈ X_s` is not `φ_s(q)` for any `q`
with `d_{g'_t}(p, q) ≤ 3ρ/5`, then `φ_s(B_{g'_t}(p, ρ/2))` avoids `B(z, c₀ρ)`. -/
theorem RegularChart.image_subset_compl_ball_of_isIntrinsicAt (hn : φ.dim ≠ 0) {s : I}
    (hs : (s : ℝ) ∈ φ.times) (hint : F.IsIntrinsicAt s) (p : φ.Carrier) {t ρ c₀ : ℝ}
    (hρ : 0 < ρ)
    (hcpt : IsCompact (closure {q | riemannianEDistOf (φ.metric t) p q < ENNReal.ofReal ρ}))
    (hcont : ∀ q, riemannianEDistOf (φ.metric t) p q < ENNReal.ofReal (ρ / 2) →
      {a | riemannianEDistOf (φ.metric s) q a < ENNReal.ofReal (c₀ * ρ)} ⊆
        {a | riemannianEDistOf (φ.metric t) q a < ENNReal.ofReal (ρ / 10)})
    {z : F.Slice s} (hz : ∀ q, riemannianEDistOf (φ.metric t) p q ≤ ENNReal.ofReal (3 * ρ / 5) →
      φ.slice ⟨s, hs⟩ q ≠ z) :
    φ.slice ⟨s, hs⟩ '' {q | riemannianEDistOf (φ.metric t) p q < ENNReal.ofReal (ρ / 2)} ⊆
      (Metric.ball z (c₀ * ρ))ᶜ := by
  rintro _ ⟨q, hq, rfl⟩ hqz
  rw [Metric.mem_ball] at hqz
  have hy' : edist (φ.slice ⟨s, hs⟩ q) z < ENNReal.ofReal (c₀ * ρ) := edist_lt_ofReal.2 hqz
  have hq06 : ∀ q', riemannianEDistOf (φ.metric t) q q' < ENNReal.ofReal (ρ / 10) →
      riemannianEDistOf (φ.metric t) p q' ≤ ENNReal.ofReal (3 * ρ / 5) := by
    intro q' hq'
    refine le_of_lt ?_
    calc riemannianEDistOf (φ.metric t) p q'
        ≤ riemannianEDistOf (φ.metric t) p q + riemannianEDistOf (φ.metric t) q q' :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 10) := ENNReal.add_lt_add hq hq'
      _ = ENNReal.ofReal (ρ / 2 + ρ / 10) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = ENNReal.ofReal (3 * ρ / 5) := by ring_nf
  have hballq : riemannianBallOf (φ.metric s) q (c₀ * ρ) ⊆
      closure {a | riemannianEDistOf (φ.metric t) p a < ENNReal.ofReal ρ} := by
    intro b hb
    refine subset_closure ((hq06 b (hcont q hq hb)).trans_lt ?_)
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith)
  obtain ⟨q', hq'z, hd⟩ := φ.exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt hs
    (φ.isLeftAccumulationTime_of_dim_ne_zero hn hs p) hint hcpt hballq hy'
  exact hz q' (hq06 q' (hcont q hq (show riemannianEDistOf (φ.metric s) q q' <
    ENNReal.ofReal (c₀ * ρ) from hd ▸ hy'))) hq'z

end Helpers

/-- **Masses of a finite cover.** If `A ⊆ ⋃_{z ∈ S} B_z` with `#S ≤ N` and each image
`f(B_z)` has `ν`-mass at most `e`, then `ν(f(A)) ≤ N e`. -/
private theorem measure_image_le_of_finset_cover {X Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : X → Y) {A : Set X} (S : Finset X) (B : X → Set X) (hcov : A ⊆ ⋃ z ∈ S, B z) {e N : ℝ}
    (hN : (S.card : ℝ) ≤ N) (he : ∀ z ∈ S, ν (f '' B z) ≤ ENNReal.ofReal e) :
    ν (f '' A) ≤ ENNReal.ofReal (N * e) := by
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  calc ν (f '' A) ≤ ν (⋃ z ∈ S, f '' B z) := by
        refine measure_mono ?_
        rw [← image_iUnion₂]
        exact image_mono hcov
    _ ≤ ∑ z ∈ S, ν (f '' B z) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ S, ENNReal.ofReal e := Finset.sum_le_sum he
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal e := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal N * ENNReal.ofReal e := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hN
    _ = ENNReal.ofReal (N * e) := (ENNReal.ofReal_mul hN0).symm

/-- The Chebyshev error is small: if `T ≤ c (256 ρ²)` with `c ≤ c₀² / (1024 (H + 1))`, then
`H T / (c₀ ρ)² ≤ 1/4`. -/
private theorem mul_div_sq_le_quarter {H T c c₀ ρ : ℝ} (hH : 0 ≤ H) (hc₀ : 0 < c₀)
    (hρ : 0 < ρ) (hT : T ≤ c * (256 * ρ ^ 2)) (hc : c ≤ c₀ ^ 2 / (1024 * (H + 1))) :
    H * T / (c₀ * ρ) ^ 2 ≤ 1 / 4 := by
  rw [div_le_iff₀ (by positivity)]
  have h1 : T ≤ c₀ ^ 2 / (1024 * (H + 1)) * (256 * ρ ^ 2) :=
    hT.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have h3 : H * (c₀ ^ 2 / (1024 * (H + 1)) * (256 * ρ ^ 2)) =
      H / (H + 1) * (c₀ * ρ) ^ 2 / 4 := by
    field_simp
    ring
  have h4 : H / (H + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h5 : 0 ≤ (c₀ * ρ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hH]

/-- The pairing error is small: if `T ≤ c (256 ρ²)` with `c ≤ c₁ / (256 (C N₀ + 1))`, then
`T (C/ρ²) N₀ (ε/c₁) ≤ ε` for `ε ≥ 0`. -/
private theorem mul_div_mul_le_of_le {T c c₁ ρ Cw N₀ ε : ℝ} (hT0 : 0 ≤ T) (hc₁ : 0 < c₁)
    (hρ : 0 < ρ) (hCw : 0 ≤ Cw) (hN₀ : 0 ≤ N₀) (hε : 0 ≤ ε) (hT : T ≤ c * (256 * ρ ^ 2))
    (hc : c ≤ c₁ / (256 * (Cw * N₀ + 1))) :
    T * (Cw / ρ ^ 2 * (N₀ * (ε / c₁))) ≤ ε := by
  have h2 : T ≤ c₁ / (256 * (Cw * N₀ + 1)) * (256 * ρ ^ 2) :=
    hT.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have h3 : c₁ / (256 * (Cw * N₀ + 1)) * (256 * ρ ^ 2) = c₁ * ρ ^ 2 / (Cw * N₀ + 1) := by
    field_simp
  rw [h3, le_div_iff₀ (by positivity)] at h2
  have h4 : T * (Cw * N₀) ≤ c₁ * ρ ^ 2 := by nlinarith
  have h5 : T * (Cw / ρ ^ 2 * (N₀ * (ε / c₁))) = T * (Cw * N₀) * ε / (c₁ * ρ ^ 2) := by
    field_simp
  rw [h5, div_le_iff₀ (by positivity)]
  nlinarith

section Main

/-- **Lemma 9.19(b), first step: `y` lies in the regular neighbourhood of `x`** (Bamler,
Inventiones 2023, `Lem_HK_regular_weak`, TeX l.5258–5317, in chart form; nodes BB1–BB4).
Lemma 9.19(b); unconditional (as Claim 9.19.1 is).

For `n ≥ 1` and `H` there is `c = c(H, n) > 0` with the following property. Let `𝒳` be an
`H`-concentrated, almost always intrinsic metric flow over an interval `I`, and `φ` a regular chart
of dimension `n`. Let `t₁ < t₂` be times of `I` in the chart interval, `r > 0` with
`t₂ - t₁ ≤ c r²`, the closure of `B_{g'_{t₂}}(p, r)` compact, `|Rm| ≤ r⁻²` on
`P(p; r, -(t₂ - t₁))`, and let chart balls agree at `t₁` around `p` up to radius `r/2`
(`RegularChart.ChartBallsAgreeAt`, the extra hypothesis of the lemma in chart form). If
`x(t₁) = φ_{t₁}(p)` is an `H`-center of `y ∈ X_{t₂}`, then `y = φ_{t₂}(q)` for some `q` with
`d_{g'_{t₂}}(p, q) < r/16`. See the module docstring for the proof. -/
theorem RegularChart.exists_riemannianEDistOf_lt_slice_eq_of_isHCenter (n : ℕ) (hn : n ≠ 0)
    (H : ℝ≥0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → F.IsHConcentrated H →
      F.IsAlmostAlwaysIntrinsic →
      ∀ (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) (t₁ t₂ : I) (h₁ : (t₁ : ℝ) ∈ φ.times) (h₂ : (t₂ : ℝ) ∈ φ.times)
        (h₁₂ : t₁ < t₂) {r : ℝ}, 0 < r → (t₂ : ℝ) - t₁ ≤ c * r ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal r}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ r (-((t₂ : ℝ) - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) →
        φ.ChartBallsAgreeAt p t₁ (r / 2) →
        ∀ y : F.Slice t₂, F.IsHCenter H t₁ t₂ h₁₂.le y (φ.slice ⟨t₁, h₁⟩ p) →
          ∃ q, riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (r / 16) ∧
            φ.slice ⟨t₂, h₂⟩ q = y := by
  -- the constants: Claim 9.19.1, the cutoff W0 and the packing number
  obtain ⟨c₀, c₁, hc₁, hc₁₀, hc₀₁, hclaim⟩ :=
    RegularChart.exists_mul_measure_image_ball_le_initial.{u} n hn 1
  have hc₀ : 0 < c₀ := hc₁.trans_le hc₁₀
  obtain ⟨Cw, hCw, hcut⟩ := RegularChart.exists_chartCutoff.{u} n hn 1
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℝ, N₀ = (30 / c₁) ^ n := ⟨_, rfl⟩
  have hN₀0 : 0 ≤ N₀ := hN₀ ▸ by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (min (1 / (512 * (n : ℝ) ^ 2))
      (c₀ ^ 2 / (1024 * ((H : ℝ) + 1)))) (c₁ / (256 * (Cw * N₀ + 1))) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hcdef]
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hc_1 : c ≤ 1 / (512 * (n : ℝ) ^ 2) := hcdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc_2 : c ≤ c₀ ^ 2 / (1024 * ((H : ℝ) + 1)) :=
    hcdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hc_3 : c ≤ c₁ / (256 * (Cw * N₀ + 1)) := hcdef ▸ min_le_right _ _
  refine ⟨c, hcpos, ?_⟩
  intro I F hI hH hai φ hdim p t₁ t₂ h₁ h₂ h₁₂ r hr hT hcpt hcurv hagree y hy
  subst hdim
  have := borelSpace_borelOf φ.Carrier
  have : LocallyCompactSpace φ.Carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡 φ.dim)
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) := ⟨by simpa using hn⟩
  have hlt : (t₁ : ℝ) < t₂ := h₁₂
  have hdc : ∀ (s : ℝ) (q : φ.Carrier), Continuous fun z => riemannianEDistOf (φ.metric s) q z :=
    fun s q => continuous_riemannianEDistOf (φ.metric s) q
  have hballm : ∀ (s R : ℝ) (q : φ.Carrier),
      MeasurableSet {z | riemannianEDistOf (φ.metric s) q z < ENNReal.ofReal R} :=
    fun s R q => (isOpen_lt (hdc s q) continuous_const).measurableSet
  -- the scale `ρ = r/16` and the smallness of `t₂ - t₁`
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = r / 16 := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρdef ▸ by positivity
  have hr2 : r ^ 2 = 256 * ρ ^ 2 := by rw [hρdef]; ring
  have hT' : (t₂ : ℝ) - t₁ ≤ c * (256 * ρ ^ 2) := hr2 ▸ hT
  have hc512 : c ≤ 1 / 512 := hc_1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith)
  have hTρ : (t₂ : ℝ) - t₁ ≤ 1 * ρ ^ 2 := by nlinarith
  have hQ : 2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)) : ℝ) ^ 2 * (r ^ 2)⁻¹) *
      ((t₂ : ℝ) - t₁) ≤ 1 := by
    rw [finrank_euclideanSpace_fin]
    have hr2' : 0 < r ^ 2 := by positivity
    have h1 : ((t₂ : ℝ) - t₁) * (512 * (φ.dim : ℝ) ^ 2) ≤ r ^ 2 := by
      have h2 := hT.trans (mul_le_mul_of_nonneg_right hc_1 hr2'.le)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h2
      exact h2
    rw [show 2 * ((φ.dim : ℝ) ^ 2 * (r ^ 2)⁻¹) * ((t₂ : ℝ) - t₁) =
      2 * (((t₂ : ℝ) - t₁) * (φ.dim : ℝ) ^ 2) / r ^ 2 by field_simp, div_le_one hr2']
    nlinarith
  -- the curvature bound on `[t₁, t₂] × B_{g'_{t₂}}(p, r)` and on smaller neighbourhoods
  have hcurv' : ∀ σ ∈ Icc (t₁ : ℝ) t₂, ∀ z ∈ riemannianBallOf (φ.metric t₂) p r,
      CheegerGromovCompactness.curvDerivNorm 0 (φ.metric σ) z ≤ (r ^ 2)⁻¹ := by
    intro σ hσ z hz
    refine hcurv (σ, z) ⟨?_, hz⟩
    rw [show (t₂ : ℝ) + -((t₂ : ℝ) - t₁) = t₁ by ring, uIcc_of_ge hlt.le]
    exact hσ
  have hsubr : ∀ R, R ≤ r → {z | riemannianEDistOf (φ.metric t₂) p z < ENNReal.ofReal R} ⊆
      {z | riemannianEDistOf (φ.metric t₂) p z < ENNReal.ofReal r} := fun R hR z hz =>
    hz.trans_le (ENNReal.ofReal_le_ofReal hR)
  have hcptR : ∀ R, R ≤ r →
      IsCompact (closure {z | riemannianEDistOf (φ.metric t₂) p z < ENNReal.ofReal R}) :=
    fun R hR => hcpt.of_isClosed_subset isClosed_closure (closure_mono (hsubr R hR))
  have hcurvR : ∀ R, R ≤ r →
      ∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ R (-((t₂ : ℝ) - t₁)),
        CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (ρ ^ 2)⁻¹ := by
    intro R hR z hz
    refine (hcurv z ⟨hz.1, hsubr R hR hz.2⟩).trans (inv_anti₀ (by positivity) ?_)
    rw [hr2]
    nlinarith
  -- Claim 9.19.1 at scale `ρ` for the backward kernels `μ_t = ν_{y;t}`, and the cutoff W0
  have hJ : Ico (t₁ : ℝ) t₂ ⊆ I := fun s hs => hI.out t₁.2 t₂.2 (Ico_subset_Icc_self hs)
  set μ := kernelFlowFrom F t₂ y hJ fun s hs => hs.2.le with hμ
  have hcl := hclaim F φ rfl p h₁ h₂ hlt.le hρ hTρ (hcptR ρ (by linarith))
    (hcurvR ρ (by linarith)) hJ μ
  obtain ⟨w, hw, hw01, hw1, hwsupp, hwder⟩ := hcut F φ rfl p h₁ h₂ hlt hρ hTρ
    (hcptR (2 * ρ) (by linarith)) (hcurvR (2 * ρ) (by linarith))
  have hwc : HasCompactSupport w :=
    (hcptR ρ (by linarith)).of_isClosed_subset (isClosed_tsupport w)
      (hwsupp.trans fun z hz => subset_closure (hz.trans_le
        (ENNReal.ofReal_le_ofReal (by linarith))))
  -- the conjugate density `v` of `μ`
  obtain ⟨v, hv0, hvμ, hveq⟩ := φ.exists_conjugateDensity hJ ordConnected_Ico μ
  have hφt : ∀ τ ∈ Ico (t₁ : ℝ) t₂, τ ∈ φ.times := fun τ hτ =>
    φ.ordConnected_times.out h₁ h₂ (Ico_subset_Icc_self hτ)
  have hlater : ∀ τ ∈ Ico (t₁ : ℝ) t₂, ∃ r', r' ∈ Ico (t₁ : ℝ) t₂ ∧ r' ∈ φ.times ∧ τ < r' := by
    intro τ hτ
    have hm : (τ + t₂) / 2 ∈ Ico (t₁ : ℝ) t₂ := ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.2]⟩
    exact ⟨(τ + t₂) / 2, hm, hφt _ hm, by linarith [hτ.2]⟩
  have hv0' : ∀ τ ∈ Ico (t₁ : ℝ) t₂, ∀ z, 0 ≤ v τ z := fun τ hτ =>
    hv0 τ hτ (hφt τ hτ) (hlater τ hτ)
  have hacc : ∀ τ (hτ : τ ∈ φ.times), IsLeftAccumulationTime I τ := fun τ hτ =>
    φ.isLeftAccumulationTime_of_dim_ne_zero hn hτ p
  have hνv : ∀ τ (hτ : τ ∈ Ico (t₁ : ℝ) t₂),
      Measure.comap (φ.slice ⟨τ, hφt τ hτ⟩) (μ.probability ⟨τ, hτ⟩).toMeasure =
        (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric τ)).withDensity
          fun z => ENNReal.ofReal (v τ z) := fun τ hτ => hvμ τ hτ (hφt τ hτ) (hlater τ hτ)
  have hvcont : ∀ τ ∈ Ico (t₁ : ℝ) t₂, Continuous (v τ) := fun τ hτ =>
    ((hveq τ τ hτ (hφt τ hτ) hτ (hφt τ hτ) (hlater τ hτ) le_rfl).sliceSmooth τ
      ⟨le_rfl, le_rfl⟩).continuous
  have hveqs : ∀ s ∈ Ico (t₁ : ℝ) t₂, IsConjugateHeatOn φ.metric t₁ s v := fun s hs =>
    hveq t₁ s (left_mem_Ico.2 hlt) h₁ hs (hφt s hs) (hlater s hs) hs.1
  have hXreal : ∀ τ ∈ Ico (t₁ : ℝ) t₂, ∫ z, w z * v τ z
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric τ) =
        (∫⁻ z, ENNReal.ofReal (w z * v τ z)
          ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric τ)).toReal := fun τ hτ =>
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => mul_nonneg
      (hw01 z).1 (hv0' τ hτ z)) (hw.continuous.mul (hvcont τ hτ)).aestronglyMeasurable
  -- BB1: Chebyshev at `t₁` on the agreeing chart ball `B_{g'_{t₁}}(p, c₀ρ)`
  have ht₁ : (t₁ : ℝ) ∈ Ico (t₁ : ℝ) t₂ := left_mem_Ico.2 hlt
  have hp2 : riemannianEDistOf (φ.metric t₂) p p < ENNReal.ofReal (ρ / 2) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by positivity)
  have hcontp := (hcl p hp2).1 t₁ (left_mem_Icc.2 hlt.le)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (H : ℝ) * ((t₂ : ℝ) - t₁) / (c₀ * ρ) ^ 2 := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := hεdef ▸ div_nonneg (mul_nonneg H.2 (sub_pos.2 hlt).le) (by positivity)
  have hε : ε ≤ 1 / 4 := hεdef ▸ mul_div_sq_le_quarter H.2 hc₀ hρ hT' hc_2
  have hcheb : F.kernel t₁ t₂ hlt.le y
      (φ.slice ⟨t₁, h₁⟩ '' riemannianBallOf (φ.metric t₁) p (c₀ * ρ))ᶜ ≤ ENNReal.ofReal ε :=
    hεdef ▸ φ.kernel_compl_image_le_of_chartBallsAgreeAt hlt.le h₁ (by positivity)
      (by rw [hρdef]; nlinarith) hagree (hcptR ρ (by linarith))
      (fun z hz => subset_closure ((hcontp hz).trans_le (ENNReal.ofReal_le_ofReal
        (by linarith)))) hy
  -- BB2: the annulus `A` carries mass `≤ N₀ ε / c₁` at every time of `[t₁, t₂)`
  obtain ⟨A, hAdef⟩ : ∃ A : Set φ.Carrier, A = {q | ENNReal.ofReal (ρ / 4) ≤
      riemannianEDistOf (φ.metric t₂) p q ∧
        riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (ρ / 2)} := ⟨_, rfl⟩
  have hAm : MeasurableSet A := by
    rw [hAdef]
    exact (isClosed_le continuous_const (hdc t₂ p)).measurableSet.inter (hballm t₂ (ρ / 2) p)
  have hAsub : A ⊆ riemannianBallOf (φ.metric t₂) p (r / 32) := by
    intro q hq
    rw [hAdef] at hq
    change riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal (r / 32)
    rw [show r / 32 = ρ / 2 by rw [hρdef]; ring]
    exact hq.2
  have hdisj : ∀ z ∈ A, φ.slice ⟨t₁, h₁⟩ '' riemannianBallOf (φ.metric t₁) z (c₀ * ρ) ⊆
      (φ.slice ⟨t₁, h₁⟩ '' riemannianBallOf (φ.metric t₁) p (c₀ * ρ))ᶜ := by
    intro z hz
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain rfl := φ.injective_slice _ hab
    rw [hAdef] at hz
    have h1 := (hcl z hz.2).1 t₁ (left_mem_Icc.2 hlt.le) ha
    have h2 := hcontp hb
    have h3 : riemannianEDistOf (φ.metric t₂) p z < ENNReal.ofReal (ρ / 4) :=
      calc riemannianEDistOf (φ.metric t₂) p z
          ≤ riemannianEDistOf (φ.metric t₂) p b + riemannianEDistOf (φ.metric t₂) b z :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (ρ / 10) + ENNReal.ofReal (ρ / 10) := by
            rw [riemannianEDistOf_comm (φ.metric t₂) b z]
            exact ENNReal.add_lt_add h2 h1
        _ = ENNReal.ofReal (ρ / 10 + ρ / 10) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ ≤ ENNReal.ofReal (ρ / 4) := ENNReal.ofReal_le_ofReal (by linarith)
    exact absurd hz.1 (not_le.2 h3)
  have hAmass : ∀ τ (hτ : τ ∈ Ico (t₁ : ℝ) t₂),
      (μ.probability ⟨τ, hτ⟩).toMeasure (φ.slice ⟨τ, hφt τ hτ⟩ '' A) ≤
        ENNReal.ofReal (N₀ * (ε / c₁)) := by
    intro τ hτ
    obtain ⟨S, hSA, hScard, hcov⟩ :=
      RicciFlow.Geometry.ChartCutoff.exists_finset_cover_of_curvDerivNorm_le
        φ.metric φ.isRicciFlowOn hlt (φ.ordConnected_times.out h₁ h₂) p hr hc₁
        (by linarith) hQ hcpt hcurv' (Ico_subset_Icc_self hτ) hAsub
    rw [finrank_euclideanSpace_fin, ← hN₀] at hScard
    refine measure_image_le_of_finset_cover _ _ S
      (fun z => riemannianBallOf (φ.metric τ) z (c₁ * ρ)) (fun a ha => ?_) hScard
      fun z hzS => ?_
    · obtain ⟨z, hzS, hza⟩ := hcov a ha
      refine mem_iUnion₂.2 ⟨z, hzS, ?_⟩
      change riemannianEDistOf (φ.metric τ) z a < ENNReal.ofReal (c₁ * ρ)
      rwa [show c₁ * ρ = c₁ * r / 16 by rw [hρdef]; ring]
    · have hzA : z ∈ A := hSA hzS
      have hzA' := hzA
      rw [hAdef] at hzA'
      have hm' : ENNReal.ofReal c₁ * (μ.probability ⟨τ, hτ⟩).toMeasure
          (φ.slice ⟨τ, hφt τ hτ⟩ '' riemannianBallOf (φ.metric τ) z (c₁ * ρ)) ≤
            ENNReal.ofReal ε :=
        ((hcl z hzA'.2).2 τ hτ).trans ((measure_mono (hdisj z hzA)).trans hcheb)
      rw [ENNReal.ofReal_div_of_pos hc₁, ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.2 hc₁).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hm'
  -- W1: the pairing at `t₁` is at most the pairing at `s` plus `(s - t₁) (C/ρ²) N₀ ε / c₁`
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, Bd = Cw / ρ ^ 2 * (N₀ * (ε / c₁)) := ⟨_, rfl⟩
  have hBd0 : 0 ≤ Bd := hBd ▸ by positivity
  have hlap : ∀ σ ∈ Ico (t₁ : ℝ) t₂,
      ∫ z, laplacian (Geometry.Connection.LeviCivita (φ.metric σ)) (φ.metric σ) w z * v σ z
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric σ) ≤ Bd := by
    intro σ hσ
    refine (φ.integral_laplacian_mul_le (hφt σ hσ) (hacc σ (hφt σ hσ)) (hνv σ hσ) (hv0' σ hσ)
      (hvcont σ hσ) (C := Cw / ρ ^ 2) (by positivity)
      (fun z => (hwder σ (Ico_subset_Icc_self hσ) z).2.1) hAm (fun z hz => ?_)
      (measure_ne_top _ _)).trans ?_
    · have hzt : z ∈ tsupport w := by
        by_contra h
        exact hz
          (RicciFlow.Analysis.Heat.BlowUp.laplacian_eq_zero_of_notMem_tsupport (φ.metric σ) hw h)
      rw [hAdef]
      exact ⟨(hwder σ (Ico_subset_Icc_self hσ) z).2.2 hz, hwsupp hzt⟩
    · refine ENNReal.toReal_le_of_le_ofReal hBd0 ?_
      rw [hBd, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left (hAmass σ hσ) zero_le
  have hTBd : ((t₂ : ℝ) - t₁) * Bd ≤ ε := hBd ▸ mul_div_mul_le_of_le (sub_pos.2 hlt).le hc₁
    hρ hCw.le hN₀0 hε0 hT' hc_3
  -- the initial pairing is at least `1 - ε`
  have hP₁ : 1 - ε ≤ ∫ z, w z * v t₁ z
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t₁) := by
    have hge := φ.measure_image_le_lintegral_ofReal_mul h₁ (hacc t₁ h₁) (hνv t₁ ht₁)
      (hballm t₁ (c₀ * ρ) p) fun q hq =>
        hw1 q ((hcontp hq).trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
    have hmass₁ : 1 - ENNReal.ofReal ε ≤
        (μ.probability ⟨t₁, ht₁⟩).toMeasure
          (φ.slice ⟨t₁, h₁⟩ '' riemannianBallOf (φ.metric t₁) p (c₀ * ρ)) := by
      have h := measure_add_measure_compl (μ := (μ.probability ⟨t₁, ht₁⟩).toMeasure)
        ((φ.measurableEmbedding_slice h₁ (hacc t₁ h₁)).measurableSet_image.2
          (hballm t₁ (c₀ * ρ) p))
      rw [measure_univ] at h
      exact (tsub_le_tsub_left hcheb 1).trans (ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h).ge
    have hfin := φ.lintegral_ofReal_mul_le_measure_image h₁ (hacc t₁ h₁) (hνv t₁ ht₁)
      (hv0' t₁ ht₁) (fun z => (hw01 z).2) MeasurableSet.univ fun z _ => mem_univ z
    rw [hXreal t₁ ht₁]
    have h := ENNReal.toReal_mono ((hfin.trans_lt (measure_lt_top _ _)).ne)
      (hmass₁.trans hge)
    rwa [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 (by linarith)) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal hε0] at h
  -- BB3: an intrinsic time `s` close to `t₂` at which the pairing is small
  by_contra hne
  simp only [not_exists, not_and] at hne
  obtain ⟨sq, hsq₂, hsqint, hsqlim⟩ :=
    hai.exists_seq_isIntrinsicAt_tendsto hI (t := t₂) ⟨t₁, t₁.2, hlt⟩
  have hsle : ∀ i, sq i ≤ t₂ := fun i => (hsq₂ i).le
  choose z hz using fun i => F.exists_isHCenter hH (sq i) t₂ (hsle i) y
  obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : Set φ.Carrier,
      K₀ = {q | riemannianEDistOf (φ.metric t₂) p q ≤ ENNReal.ofReal (3 * ρ / 5)} := ⟨_, rfl⟩
  have hK₀sub : ∀ q ∈ K₀, riemannianEDistOf (φ.metric t₂) p q < ENNReal.ofReal ρ := by
    intro q hq
    rw [hK₀def] at hq
    exact lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith))
  have hK₀ : IsCompact K₀ := by
    refine (hcptR ρ (by linarith)).of_isClosed_subset ?_ fun q hq => subset_closure (hK₀sub q hq)
    rw [hK₀def]
    exact isClosed_le (hdc t₂ p) continuous_const
  have hev₁ := φ.eventually_forall_slice_ne_of_isHCenter_of_subset_times hK₀
    (φ.ordConnected_times.out h₁ h₂)
    (fun _ q hq => hne q ((hK₀sub q hq).trans_le (ENNReal.ofReal_le_ofReal (by linarith))))
    hsle hsqlim hz
  have hev₂ : ∀ᶠ i in atTop, (t₁ : ℝ) < sq i := hsqlim.eventually (lt_mem_nhds hlt)
  have hev₃ : ∀ᶠ i in atTop, (H : ℝ) * ((t₂ : ℝ) - sq i) / (c₀ * ρ) ^ 2 < 1 / 4 := by
    have h := (((tendsto_const_nhds (x := (t₂ : ℝ))).sub hsqlim).const_mul (H : ℝ)).div_const
      ((c₀ * ρ) ^ 2)
    rw [sub_self, mul_zero, zero_div] at h
    exact h.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨i, hi₁, hi₂, hi₃⟩ := (hev₁.and (hev₂.and hev₃)).exists
  have hsI : (sq i : ℝ) ∈ Ico (t₁ : ℝ) t₂ := ⟨hi₂.le, hsq₂ i⟩
  have hsφ : (sq i : ℝ) ∈ φ.times := hφt _ hsI
  have hfar := φ.image_subset_compl_ball_of_isIntrinsicAt hn hsφ (hsqint i) p hρ
    (hcptR ρ (by linarith)) (fun q hq => (hcl q hq).1 _ (Ico_subset_Icc_self hsI))
    (z := z i) fun q hq => hi₁ ⟨hi₂.le, (hsq₂ i).le⟩ q (by rw [hK₀def]; exact hq)
  have hPs : ∫ z, w z * v (sq i) z
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric (sq i)) < 1 / 4 := by
    rw [hXreal _ hsI]
    have hcheb_s : F.kernel (sq i) t₂ (hsle i) y (Metric.ball (z i) (c₀ * ρ))ᶜ ≤
        ENNReal.ofReal ((H : ℝ) * ((t₂ : ℝ) - sq i) / (c₀ * ρ) ^ 2) := by
      refine (kernel_compl_ball_le_of_isHCenter F (sq i) t₂ (hsle i) (hz i)
        (by positivity)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
    have hle := (φ.lintegral_ofReal_mul_le_measure_image hsφ (hacc _ hsφ) (hνv _ hsI)
      (hv0' _ hsI) (fun z => (hw01 z).2) (hballm t₂ (ρ / 2) p) fun q hq =>
        hwsupp (subset_tsupport w hq)).trans ((measure_mono hfar).trans hcheb_s)
    have hnn : 0 ≤ (H : ℝ) * ((t₂ : ℝ) - sq i) / (c₀ * ρ) ^ 2 :=
      div_nonneg (mul_nonneg H.2 (by linarith [hsI.2])) (by positivity)
    exact (ENNReal.toReal_le_of_le_ofReal hnn hle).trans_lt hi₃
  -- BB4: the contradiction
  have hW1 := φ.integral_mul_le_integral_mul_add hi₂ h₁ hsφ hw hwc (hveqs (sq i) hsI) (B := Bd)
    fun σ hσ => hlap σ ⟨hσ.1.le, hσ.2.trans hsI.2⟩
  have h7 : ((sq i : ℝ) - t₁) * Bd ≤ ((t₂ : ℝ) - t₁) * Bd :=
    mul_le_mul_of_nonneg_right (by linarith [hsI.2]) hBd0
  linarith

end Main

end Bamler.MetricFlow

end
