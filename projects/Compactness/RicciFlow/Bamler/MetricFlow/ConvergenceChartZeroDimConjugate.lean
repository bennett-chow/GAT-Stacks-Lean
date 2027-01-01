/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LimitMapConjugateFieldZeroDim
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAdapter
import RicciFlow.Bamler.MetricFlow.Lemma923MapStageDensity
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceZeroDimMassPos
import RicciFlow.Bamler.Spacetime.FlowBox
import DifferentialGeometry.Analysis.Calculus.MapConvergence.EventualCongruence
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Locality

/-!
# Theorem 9.21(f) for the chart `φ_∞` of Lemma 9.23 in dimension `0` (A0d's `hf`)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21(f) (`Thm_smooth_convergence`, arXiv v2 `synthflow31-arxiv-2.tex`) in the owner's
atlas form (F0's `ConjugateTendsto`), for the objects of the proof of Lemma 9.23: the chart
`φ_∞ = X.toRegularChart hheat hconj` (carrier `ULift M'`, times the window `(lo, hi)`), the stage
charts `D.chart ∘ Φ.d` and the stage maps `stageMap`. Lane S7, part (b): A0d's open binder `hf`
(`KernelExtension.exists_convergenceChart_of_conjugateTendsto`) when the realization has dimension
`0`; lane L7F treats nonzero dimension.

## Main results

* `CInfLocConvergesOn.of_eventually_eqOn` (generic): if `f k = f_∞` near every point of `S` for
  large `k`, then `f k → f_∞` in `C^∞_loc` on `S`.
* `Realization.chart_slice_eq_of_dim_eq_zero` (generic `E`): a stage slice of a realization at a
  window time is the single point of a `0`-dimensional chart.
* `KernelExtension.ofReal_density_mul_volume_singleton_eq_one`: in dimension `0`, the chart
  density `v_∞` of a conjugate heat flow of `X^∞` (in the sense of `IsChartDensityBefore`, F0) at
  a chart point is `1 / vol{q}` (the point mass is `1`, Claim 9.23.8(a) for `n = 0`).
* `KernelExtension.density_pos_of_isChartDensityBefore`: **positivity**: that density is `> 0`.
* `KernelExtension.stage_density_eq_of_isChartDensityBefore`: the stage densities read through
  the stage maps are **equal** to the limit density on the window, below both terminal times.
* `KernelExtension.conjugateTendsto_toRegularChart_zero`: **A0d's `hf` in dimension `0`**: for
  every subsequence `κ`, F0's `ConjugateTendsto` for `φ_∞`, the stage charts and the stage maps.
* `KernelExtension.exists_convergenceChart_of_isChartRealization_zero`: the atlas member of
  Theorem 9.21 built from `φ_∞` of a chart realization of dimension `0`, with `hf` discharged.

## Proof

The domain of F0's `ConjugateTendsto` is V-9's corrected one: times in `interior lim.times`
(here the window `(lo, hi)`) and below `T none`. On it both densities are pinned exactly. For the
limit, `IsChartDensityBefore` at `φ_∞` evaluated at `{q}` gives
`ofReal (v_∞(φ_∞(q, s))) · vol{q} = μ_∞,s{φ_{∞,s}(q)} = 1`
(`measure_singleton_eq_one_of_heatField`, a later time below `T none` exists). So `vol{q}` is in
`(0, ∞)` and `v_∞ > 0` there: F0's density identity pins only `max v 0` (it is stated with
`ENNReal.ofReal`), and this positivity is what makes the pinning exact. For the stages, the stage
chart has dimension `0` (`D.IsSmooth`), so the stage slice at a window time is a single point
(`RegularChart.slice_eq_of_dim_eq_zero` with the standing assumptions from `D.timewise`) of mass
`1`; pulling the stage identity back along the stage map
(`RegularChart.comap_slice_comp_eq_withDensity`, with the chart metric of `φ_∞`: in dimension `0`
all metrics agree) gives `ofReal (v_k(ψ_k(q, s))) · vol{q} = 1` with the same `vol{q}`. Hence
`v_k ∘ ψ_k = v_∞` on `(lo, min hi b) × M'` as soon as `T (some k) > b`, for any `b < T none`, and
eventual equality near every point gives `C^∞_loc` convergence. Neither the convergence
hypothesis on the conjugate heat flows nor `StrictMono κ` is used.

## Labels

`conjugateTendsto_toRegularChart_zero` and `exists_convergenceChart_of_isChartRealization_zero`
are **C** given their hypotheses, as L7F, on statement-level grounds only: the corrected domain
(below `T none`, inside `interior lim.times`), the subsequential atlas form (every `κ`), and `Φ`,
which exists on `MassPos`; `n = 0`, `HeatField`, `ConjugateField`, `D.IsSmooth` (resp.
`IsChartRealization`) are given. The other results are **P**. There is no new K and no named
`Prop` packaging a conclusion.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

/-- **`C^∞_loc` convergence from eventual equality near every point**: if every point of `S` has a
neighbourhood on which `f k = f_∞` for all large `k`, then `f k → f_∞` in `C^∞_loc` on `S`
(F0's `CInfLocConvergesOn`, the convergence of Theorem 9.21(f)): locally uniformly, and in every
smooth chart with all derivatives on compacts (`MapCInfConvergenceOnCompacts.of_nhds` and
`MapCPConvergenceOn.congr_eventually` from the constant sequence). Infrastructure (P). -/
theorem CInfLocConvergesOn.of_eventually_eqOn {n : ℕ} {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {S : Set (ℝ × M)} {f : ℕ → ℝ × M → ℝ}
    {fInf : ℝ × M → ℝ} (h : ∀ z ∈ S, ∃ U ∈ 𝓝 z, ∀ᶠ k in atTop, EqOn (f k) fInf U) :
    CInfLocConvergesOn (n := n) S f fInf := by
  refine ⟨fun u hu z hz => ?_, fun c _ => ?_⟩
  · obtain ⟨U, hU, hev⟩ := h z hz
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hev.mono fun k hk y hy => by
      rw [hk hy]
      exact refl_mem_uniformity hu⟩
  · refine MapCInfConvergenceOnCompacts.of_nhds fun x hx => ?_
    obtain ⟨U, hU, hev⟩ := h (c.symm x) hx.2
    obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.1 hU
    have hVo : IsOpen (c.target ∩ c.symm ⁻¹' U') :=
      c.continuousOn_symm.isOpen_inter_preimage c.open_target hU'o
    refine ⟨c.target ∩ c.symm ⁻¹' U', hVo.mem_nhds ⟨hx.1, hxU'⟩, fun K _ hKV p => ?_⟩
    have h0 : MapCPConvergenceOn K p (fun _ z => fInf (c.symm z)) (fun z => fInf (c.symm z)) :=
      fun ε hε => ⟨0, fun _ _ _ _ _ _ => by simp [mapDerivNorm, hε.le]⟩
    exact h0.congr_eventually hVo hKV (hev.mono fun k hk z hz => hk (hU'U hz.2)) fun _ _ => rfl

namespace Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

section Stage

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **A stage slice at a window time is a point in dimension `0`**: if the chart `φ_k` of the
realization has dimension `0`, every point of `X^{idx k}_w`, `w` a window time, is `φ_{k,w}(q)`,
for every `q`. `RegularChart.slice_eq_of_dim_eq_zero` (node Z0 of Lemma 9.19(b)) with an earlier
window time, and the standing assumptions of Section 9.4 from the realization (`timewise`, off
the null set `E_∞`), as in `Realization.massPos_of_eventually_dim_eq_zero`. Infrastructure (P). -/
theorem Realization.chart_slice_eq_of_dim_eq_zero (D : Realization P C J H L τ xInf xs) {k : ℕ}
    (hk : (D.chart k).dim = 0) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) (q : (D.chart k).Carrier)
    (z : (P (some (D.idx k))).flow.Slice ⟨w, D.times_some k hw⟩) :
    (D.chart k).slice ⟨w, (D.window_openTimes k (Ioo_subset_Icc_self hw)).1⟩ q = z := by
  obtain ⟨w₀, hw₀, hw₀E⟩ := exists_mem_Ioo_notMem_of_null D.lo_lt_hi D.volume_E
  have hS := D.timewise w₀ ⟨(P none).subset (D.times_none hw₀), hw₀E⟩ id strictMono_id
  obtain ⟨w₁, hw₁lo, hw₁⟩ := exists_between hw.1
  have hw₁mem : w₁ ∈ Ioo D.lo D.hi := ⟨hw₁lo, hw₁.trans hw.2⟩
  have heq : (P (some (D.idx k))).times = I (some (D.idx k)) :=
    (P (some (D.idx k))).subset.antisymm (hS.fullyDefined (some k))
  have hI : (P (some (D.idx k))).times.OrdConnected := by
    rw [heq]
    exact hS.ordConnected (some k)
  have hIl : ∀ t ∈ (P (some (D.idx k))).times, ∃ s ∈ (P (some (D.idx k))).times, s < t := by
    rw [heq]
    exact hS.leftOpen (some k)
  exact (D.chart k).slice_eq_of_dim_eq_zero hk hI hIl (hS.hConcentrated (some k))
    (hS.almostAlwaysIntrinsic k) q (t₁ := ⟨w₁, D.times_some k hw₁mem⟩)
    (t₂ := ⟨w, D.times_some k hw⟩) (D.window_openTimes k (Ioo_subset_Icc_self hw₁mem)).1
    (D.window_openTimes k (Ioo_subset_Icc_self hw)).1 hw₁ z

end Stage

section General

variable {n : ℕ} {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

/-- **The limit density at a chart point in dimension `0`**: for a conjugate heat flow `μ` of
`X^∞` before `T₀` with chart density `v` (F0's `IsChartDensityBefore`, the density line of
Theorem 9.21(f)), at a point `q` of the chart `φ_∞` and a window time `s < T₀`,
`ofReal (v(φ_∞(q, s))) · vol_{g'_s}{q} = 1`: the density identity at `φ_∞`, evaluated at `{q}`
(`RegularChart.measure_image_slice_of_sigmaCompact`), and the point mass `μ_s{φ_{∞,s}(q)} = 1`
(Claim 9.23.8(a) for `n = 0`, `measure_singleton_eq_one_of_heatField`, with a later window time
below `T₀`). Infrastructure (P). -/
theorem KernelExtension.ofReal_density_mul_volume_singleton_eq_one (h0 : n = 0)
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField) {T₀ : ℝ}
    (μ : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio T₀ ⊆ (P none).times)).ConjugateHeatFlow)
    {v : (P none).flow.SpaceTime → ℝ} (hv : IsChartDensityBefore (P none).flow T₀ μ v)
    (q : (X.toRegularChart hheat hconj).Carrier) {s : ℝ} (hs : s ∈ Ioo D.lo D.hi)
    (hsT : s < T₀) :
    ENNReal.ofReal (v ((X.toRegularChart hheat hconj).toSpaceTime (q, ⟨s, hs⟩))) *
      riemannianVolumeMeasure (𝓡 (X.toRegularChart hheat hconj).dim)
        (X.toRegularChart hheat hconj).Carrier ((X.toRegularChart hheat hconj).metric s) {q} =
      1 := by
  have := borelSpace_borelOf (X.toRegularChart hheat hconj).Carrier
  have hs' : s ∈ (X.toRegularChart hheat hconj).openTimes :=
    ⟨hs, X.toRegularChart_times_mem_nhdsWithin hheat hconj hs⟩
  have himg := RegularChart.measure_image_slice_of_sigmaCompact hs'.1
    (hv (X.toRegularChart hheat hconj) s hs' hsT).2 (measurableSet_singleton q)
  rw [image_singleton, lintegral_singleton] at himg
  obtain ⟨t', hst', ht'⟩ := exists_between (lt_min hs.2 hsT)
  have ht'w : t' ∈ Ioo D.lo D.hi := ⟨hs.1.trans hst', ht'.trans_le (min_le_left _ _)⟩
  have key := X.measure_singleton_eq_one_of_heatField h0 hheat inter_subset_left μ
    ⟨D.times_none hs, hsT⟩ ⟨D.times_none ht'w, ht'.trans_le (min_le_right _ _)⟩ hst' hs ht'w
    (ULift.down (q : ULift.{u} D.spaceOpens))
  exact himg.symm.trans key

/-- **Positivity of the limit density in dimension `0`** (the version issue of F0's
`IsChartDensityBefore`, which pins only `max v 0`): for a conjugate heat flow `μ` of `X^∞`
before `T₀` with chart density `v`, `v(φ_∞(q, s)) > 0` at every point `q` of `φ_∞` and every window
time `s < T₀`. The product `ofReal (v(φ_∞(q, s))) · vol{q}` is `1`
(`ofReal_density_mul_volume_singleton_eq_one`), so its first factor is nonzero. This is the
checked form of the lead's dichotomy route: the Gaussian regularization law at `T = 0` and
`HeatField` give the point mass `1` (`kernel_singleton_eq_one_of_heatField`). Infrastructure
(P). -/
theorem KernelExtension.density_pos_of_isChartDensityBefore (h0 : n = 0)
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField) {T₀ : ℝ}
    (μ : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio T₀ ⊆ (P none).times)).ConjugateHeatFlow)
    {v : (P none).flow.SpaceTime → ℝ} (hv : IsChartDensityBefore (P none).flow T₀ μ v)
    (q : (X.toRegularChart hheat hconj).Carrier) {s : ℝ} (hs : s ∈ Ioo D.lo D.hi)
    (hsT : s < T₀) :
    0 < v ((X.toRegularChart hheat hconj).toSpaceTime (q, ⟨s, hs⟩)) := by
  have h1 := X.ofReal_density_mul_volume_singleton_eq_one h0 hheat hconj μ hv q hs hsT
  refine ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 fun h => ?_)
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- **The stage densities equal the limit density in dimension `0`** (the pinning step of
Theorem 9.21(f) for `φ_∞`): for a conjugate heat flow `μ'` of the stage `X^{idx (Φ.d k)}` before
`T'` with chart density `v'`, and `μ`, `v` for `X^∞` before `T₀` as above, at a point `q` of
`φ_∞` and a window time `s < T', T₀`, `v'(ψ_k(q, s)) = v(φ_∞(q, s))`, `ψ_k(q, s)` the stage chart
at `stageMap k q`. The stage chart has dimension `0` (`D.IsSmooth`), so the stage slice is a point
of mass `1` (`Realization.chart_slice_eq_of_dim_eq_zero`); the stage identity pulled back along
`stageMap k` (`RegularChart.comap_slice_comp_eq_withDensity`, with the chart metric of `φ_∞`)
gives `ofReal (v'(ψ_k(q, s))) · vol{q} = 1`, and the limit gives the same with `v(φ_∞(q, s)) > 0`.
Infrastructure (P). -/
theorem KernelExtension.stage_density_eq_of_isChartDensityBefore (h0 : n = 0)
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField)
    (hsm : D.IsSmooth) (k : ℕ) {T' : ℝ}
    (μ' : ((P (some (D.idx (Φ.d k)))).flow.restrict
      (inter_subset_left : (P (some (D.idx (Φ.d k)))).times ∩ Iio T' ⊆
        (P (some (D.idx (Φ.d k)))).times)).ConjugateHeatFlow)
    {v' : (P (some (D.idx (Φ.d k)))).flow.SpaceTime → ℝ}
    (hv' : IsChartDensityBefore (P (some (D.idx (Φ.d k)))).flow T' μ' v') {T₀ : ℝ}
    (μ : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio T₀ ⊆ (P none).times)).ConjugateHeatFlow)
    {v : (P none).flow.SpaceTime → ℝ} (hv : IsChartDensityBefore (P none).flow T₀ μ v)
    (q : (X.toRegularChart hheat hconj).Carrier) {s : ℝ} (hs : s ∈ Ioo D.lo D.hi)
    (hsT' : s < T') (hsT : s < T₀) :
    v' ((D.chart (Φ.d k)).toSpaceTime (X.stageMap hheat hconj k q,
        ⟨s, (D.window_openTimes (Φ.d k) (Ioo_subset_Icc_self hs)).1⟩)) =
      v ((X.toRegularChart hheat hconj).toSpaceTime (q, ⟨s, hs⟩)) := by
  have hs' : s ∈ (D.chart (Φ.d k)).openTimes :=
    D.window_openTimes (Φ.d k) (Ioo_subset_Icc_self hs)
  have hst : s ∈ (D.chart (Φ.d k)).times := hs'.1
  have hlimid := X.ofReal_density_mul_volume_singleton_eq_one h0 hheat hconj μ hv q hs hsT
  have hpos := X.density_pos_of_isChartDensityBefore h0 hheat hconj μ hv q hs hsT
  have hdim : (D.chart (Φ.d k)).dim = 0 :=
    (dim_eq_of_isLocalDiffeomorphAt ((hsm (Φ.d k)).1 ⟨L.center, L.center_mem⟩)).symm.trans h0
  have hχ := X.isLocalDiffeomorph_stageMap hheat hconj hsm k
  have hinj : Function.Injective (X.stageMap hheat hconj k) := fun _ _ hab =>
    ULift.ext (Subtype.ext (D.injective_toCarrier (Φ.d k) hab))
  have := borelSpace_borelOf (X.toRegularChart hheat hconj).Carrier
  have := borelSpace_borelOf (D.chart (Φ.d k)).Carrier
  have hcont := (hv' (D.chart (Φ.d k)) s hs' hsT').1
  have hpull := RegularChart.comap_slice_comp_eq_withDensity (D.chart (Φ.d k))
    (E := EuclideanSpace ℝ (Fin (X.toRegularChart hheat hconj).dim))
    (N := (X.toRegularChart hheat hconj).Carrier) ((X.toRegularChart hheat hconj).metric s) hχ
    hinj hst (fun p a b => by
      have := subsingleton_euclideanSpace_of_eq_zero hdim
      have : Subsingleton (EuclideanSpace ℝ (Fin (X.toRegularChart hheat hconj).dim)) :=
        subsingleton_euclideanSpace_of_eq_zero h0
      rw [metric_inner_eq_zero_of_subsingleton, metric_inner_eq_zero_of_subsingleton]) _
    (ENNReal.measurable_ofReal.comp hcont.measurable) (hv' (D.chart (Φ.d k)) s hs' hsT').2
  have hemb : MeasurableEmbedding
      (fun p => (D.chart (Φ.d k)).slice ⟨s, hst⟩ (X.stageMap hheat hconj k p)) :=
    measurableEmbedding_of_continuous_of_injective_of_sigmaCompact
      (((D.chart (Φ.d k)).continuous_slice _).comp hχ.contMDiff.continuous)
      (((D.chart (Φ.d k)).injective_slice _).comp hinj)
  have hu : ({(D.chart (Φ.d k)).slice ⟨s, hst⟩ (X.stageMap hheat hconj k q)} :
      Set ((P (some (D.idx (Φ.d k)))).flow.Slice ⟨s, D.times_some (Φ.d k) hs⟩)) = univ :=
    eq_univ_of_forall fun z =>
      (D.chart_slice_eq_of_dim_eq_zero hdim hs (X.stageMap hheat hconj k q) z).symm
  have hone : (μ'.probability ⟨s, ⟨(D.chart (Φ.d k)).times_subset hst, hsT'⟩⟩).toMeasure
      ((fun p => (D.chart (Φ.d k)).slice ⟨s, hst⟩ (X.stageMap hheat hconj k p)) '' {q}) = 1 :=
    (congrArg (fun B => (μ'.probability ⟨s, ⟨(D.chart (Φ.d k)).times_subset hst, hsT'⟩⟩).toMeasure
      B) ((image_singleton (f := fun p => (D.chart (Φ.d k)).slice ⟨s, hst⟩
        (X.stageMap hheat hconj k p)) (a := q)).trans hu)).trans measure_univ
  have hq := ((hemb.comap_apply _ {q}).symm.trans
    (congrArg (fun ν : Measure (X.toRegularChart hheat hconj).Carrier => ν {q}) hpull)).symm.trans
    hone
  rw [withDensity_apply _ (measurableSet_singleton q), lintegral_singleton] at hq
  have hstage : ENNReal.ofReal (v' ((D.chart (Φ.d k)).toSpaceTime
      (X.stageMap hheat hconj k q, ⟨s, hst⟩))) *
      riemannianVolumeMeasure (𝓡 (X.toRegularChart hheat hconj).dim)
        (X.toRegularChart hheat hconj).Carrier ((X.toRegularChart hheat hconj).metric s) {q} =
      1 := hq
  set V := riemannianVolumeMeasure (𝓡 (X.toRegularChart hheat hconj).dim)
    (X.toRegularChart hheat hconj).Carrier ((X.toRegularChart hheat hconj).metric s) {q}
  have hV0 : V ≠ 0 := fun h => by
    rw [h, mul_zero] at hlimid
    exact zero_ne_one hlimid
  have hVt : V ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne'] at hlimid
    exact ENNReal.top_ne_one hlimid
  have heq := (ENNReal.mul_left_inj hV0 hVt).1 (hstage.trans hlimid.symm)
  have hpos' : 0 < ENNReal.ofReal (v' ((D.chart (Φ.d k)).toSpaceTime
      (X.stageMap hheat hconj k q, ⟨s, hst⟩))) := by
    rw [heq]
    exact ENNReal.ofReal_pos.2 hpos
  exact (ENNReal.ofReal_eq_ofReal_iff (ENNReal.ofReal_pos.1 hpos').le hpos.le).1 heq

/-- **A0d's `hf` in dimension `0`: Theorem 9.21(f) for `φ_∞`** (Definitions 6.7 and 6.10 through
F0's `ConjugateTendsto`; the density line `dμ_t = v dg_t` of Claim 9.23.4(a) and Definition
9.11(5) through `IsChartDensityBefore`). For a realization of dimension `0` (`n = 0`), smooth
(`D.IsSmooth`), and every kernel extension `X` with `HeatField` and `ConjugateField`: for every
subsequence `κ`, conjugate heat flows of the reindexed stages and of `X^∞` before terminal times
`T o → T none`, with chart densities `v o`, have `v_k ∘ ψ_k → v_∞` in `C^∞_loc` on V-9's corrected
domain: times inside `interior lim.times = (lo, hi)` and below `T none`. On that domain the
densities agree exactly for large `k` (`stage_density_eq_of_isChartDensityBefore`); the
convergence hypothesis on the flows and `StrictMono κ` are not used. -/
theorem KernelExtension.conjugateTendsto_toRegularChart_zero (h0 : n = 0)
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField)
    (hsm : D.IsSmooth) :
    ∀ κ : ℕ → ℕ, StrictMono κ →
      ConjugateTendsto (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ))
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k)) := by
  intro κ _ T hT μ v J₀ _ hv
  refine CInfLocConvergesOn.of_eventually_eqOn fun z hz => ?_
  obtain ⟨hz1, hz2⟩ := hz
  have hz1' : z.1 ∈ Ioo D.lo D.hi := by
    simpa only [KernelExtension.toRegularChart_times, interior_Ioo] using hz1
  obtain ⟨b, hzb, hbT⟩ := exists_between hz2
  refine ⟨Ioo D.lo (min D.hi b) ×ˢ univ, (isOpen_Ioo.prod isOpen_univ).mem_nhds
    (mk_mem_prod ⟨hz1'.1, lt_min hz1'.2 hzb⟩ (mem_univ z.2)), ?_⟩
  filter_upwards [hT.eventually (lt_mem_nhds hbT)] with k hk
  rintro ⟨w, q⟩ ⟨hw, -⟩
  have hwI : w ∈ Ioo D.lo D.hi := ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
  have hwb : w < b := hw.2.trans_le (min_le_right _ _)
  have hφ : w ∈ (D.chart (Φ.d (κ k))).times :=
    (D.window_openTimes (Φ.d (κ k)) (Ioo_subset_Icc_self hwI)).1
  have hlim : w ∈ (X.toRegularChart hheat hconj).times := hwI
  simp only [pullFun, hφ, hlim, dite_true, id]
  exact X.stage_density_eq_of_isChartDensityBefore h0 hheat hconj hsm (κ k) (μ (some k))
    (hv (some k)) (μ none) (hv none) q hwI (hwb.trans hk) (hwb.trans hbT)

end General

/-! ### Chart realizations -/

section Chart

variable {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {rc : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier} {hrc : 0 < rc} {r₁ R₁ : ℝ}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hrc r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **The atlas member of Theorem 9.21 built from `φ_∞` for a chart realization of dimension
`0`, with (f) discharged**: A0d's `exists_convergenceChart_of_conjugateTendsto` (Theorem 9.21(c)
by Air's CP-c4) with `D.IsSmooth` from `IsChartRealization` and the hereditary Theorem 9.21(f)
(Definitions 6.7/6.10, F0's `ConjugateTendsto` on V-9's corrected domain: below `T none`, inside
`interior lim.times`) from `conjugateTendsto_toRegularChart_zero`. With `HeatField` from L6b and
`ConjugateField` (Claim 9.23.8(a)) from `conjugateField_of_isChartRealization_zero` every
hypothesis is available for chart realizations. -/
theorem KernelExtension.exists_convergenceChart_of_isChartRealization_zero (h0 : n = 0)
    {Φ : LimitMap D} {Cs : ℝ} (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) (h : D.IsChartRealization ψ hn yk) :
    ∃ K : ConvergenceChart (fun o => P (o.map (D.idx ∘ Φ.d)))
        (C.reindex (Option.map (D.idx ∘ Φ.d))) J,
      K.lim = X.toRegularChart hheat hconj ∧ ∀ k, K.chart k = D.chart (Φ.d k) :=
  X.exists_convergenceChart_of_conjugateTendsto hheat hconj h.isSmooth
    (X.conjugateTendsto_toRegularChart_zero h0 hheat hconj h.isSmooth)

end Chart

end Lemma923Map

end Bamler.MetricFlow.SmoothConvergence

end
