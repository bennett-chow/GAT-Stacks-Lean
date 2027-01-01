/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxMetric
import RicciFlow.Bamler.MetricFlow.FlowBoxMapExamples

/-!
# Checks of the pulled-back Ricci flow on the flow box (lane FB-5b)

Companion of `RicciFlow.Bamler.MetricFlow.FlowBoxMetric` and
`RicciFlow.Geometry.Metric.Family.OpenPullback`.

- Abstract consumers of every headline: the metric `g'_r = Φ_r^* g_r` and `Φ_r` as a local
  isometry, the default and the initial time (`g'_t = g_t|_S`, the bridge FB-6 uses), the chart
  form over an interval of times, Ricci naturality, the equation and local smoothness, the Ricci
  flow on a set of times that is neither open nor connected, and FB-9's combination with the hull
  `IsUnscathed.exists_flowBoxTimes`: the `metric`, `isRicciFlowOn`, `slice` and `isOpenEmbedding`
  fields of the regular chart with carrier `S ⊆ B(x, A)` and time interval `J`.
- On the shrinking round sphere (`sphereFlow`): for every open `S` of a slice manifold, near every
  point, `g'_r = θ^*(|r| g₀)` for every `r < 0`, read through the identity chart `sphereChart`;
  the flow-box metric is a Ricci flow on all of `(-∞, 0)` and on the hull of an open window over
  the slice ball.
- A multi-chart check: from the slice at time `-3`, the Ricci flow equation of `g'` at every time
  of `(-2, 0)` is read through the chart `sphereChartOn (-2, 0)`, which is not the base chart.
- The generic lemmas of `OpenPullback` on a constant family.
-/

open Set Filter Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Heat.Evolving
open Bamler.MetricFlow
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow.SliceManifold

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-! ### Abstract consumers -/

/-- **The metric and the local isometry** (for FB-6): at a survival time `r`, `g'_r = Φ_r^* g_r`,
so `Φ_r` preserves the inner products of `g'_r` and `g_r`, and its Ricci tensors. -/
example (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (y : S) (v w : TangentSpace (𝓡 n) y) :
    flowBoxMetric hI hIn hcompat S r =
        localPullMetric (SliceManifold.metric F r n) (flowBoxMap hI hIn hcompat S r hr)
          (isLocalDiffeomorph_flowBoxMap hI hIn hcompat S r hr) ∧
      (flowBoxMetric hI hIn hcompat S r).inner y v w =
        (SliceManifold.metric F r n).inner (flowBoxMap hI hIn hcompat S r hr y)
          (mfderiv (𝓡 n) (𝓡 n) (flowBoxMap hI hIn hcompat S r hr) y v)
          (mfderiv (𝓡 n) (𝓡 n) (flowBoxMap hI hIn hcompat S r hr) y w) ∧
      ricciTensor (flowBoxMetric hI hIn hcompat S r) y v w =
        ricciTensor (SliceManifold.metric F r n) (flowBoxMap hI hIn hcompat S r hr y)
          (mfderiv (𝓡 n) (𝓡 n) (flowBoxMap hI hIn hcompat S r hr) y v)
          (mfderiv (𝓡 n) (𝓡 n) (flowBoxMap hI hIn hcompat S r hr) y w) :=
  ⟨flowBoxMetric_eq hI hIn hcompat S r hr, inner_flowBoxMetric hI hIn hcompat S r hr y v w,
    ricciTensor_flowBoxMetric hI hIn hcompat S r hr y v w⟩

/-- **The initial time and the default** (the bridge for FB-6): `g'_t` is the slice metric
restricted to `S`, and at a time until which some point of `S` does not survive the metric is
`g'_t`. -/
example (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ¬ ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) :
    flowBoxMetric hI hIn hcompat S t = (SliceManifold.metric F t n).restrictOpen S ∧
      flowBoxMetric hI hIn hcompat S r = (SliceManifold.metric F t n).restrictOpen S :=
  ⟨flowBoxMetric_self hI hIn hcompat S,
    (flowBoxMetric_of_not_forall hI hIn hcompat S hr).trans (flowBoxMetric_self hI hIn hcompat S)⟩

/-- **The chart form over an interval of times**: if `S` survives on `J` and `r₀ ∈ J`, near `y₀`
one map `θ` gives `g'_r = θ^* g^ψ_r` and `Ric(g'_r) = θ^* Ric(g^ψ_r)` for every `r` of
`ψ.openTimes ∩ J`, a neighbourhood of `r₀` in `J`. -/
example (S : Opens (SliceManifold F t n)) {J : Set ℝ} (hJI : J ⊆ I)
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) (y₀ : S) {r₀ : ℝ} (hr₀ : r₀ ∈ J) :
    ∃ (ψ : F.RegularChart) (V : Set S) (θ : S → ψ.Carrier), IsOpen V ∧ y₀ ∈ V ∧
      ψ.openTimes ∩ J ∈ 𝓝[J] r₀ ∧ ∀ r ∈ ψ.openTimes ∩ J, ∀ y ∈ V, ∀ v w : TangentSpace (𝓡 n) y,
        (flowBoxMetric hI hIn hcompat S r).inner y v w =
          (ψ.metric r).inner (θ y) (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y v)
            (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y w) ∧
        ricciTensor (flowBoxMetric hI hIn hcompat S r) y v w =
          ricciTensor (ψ.metric r) (θ y) (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y v)
            (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y w) := by
  obtain ⟨ψ, hr₀ψ, hn, V, θ, hVo, hy₀V, hθ, -, -, hΦ⟩ :=
    exists_flowBoxMap_eq_toSliceManifold hI hIn hcompat y₀ (hsurv _ y₀.2 hr₀)
  refine ⟨ψ, V, θ, hVo, hy₀V,
    inter_mem (nhdsWithin_mono _ hJI (ψ.openTimes_mem_nhdsWithin r₀ hr₀ψ)) self_mem_nhdsWithin,
    fun r hr y hy v w => ?_⟩
  have hev : flowBoxMap hI hIn hcompat S r (fun z hz => hsurv z hz hr.2) =ᶠ[𝓝 y]
      ψ.toSliceManifold hr.1 hn ∘ θ := by
    filter_upwards [hVo.mem_nhds hy] with z hz using hΦ r hr.1 _ z hz
  have hθy := (hθ ⟨y, hy⟩).contMDiffAt.mdifferentiableAt (by simp)
  exact ⟨inner_flowBoxMetric_eq_of_eventuallyEq hI hIn hcompat S _ hr.1 hn hev hθy v w,
    ricciTensor_flowBoxMetric_eq_of_eventuallyEq hI hIn hcompat S _ hr.1 hn hev hθy v w⟩

/-- **The Ricci flow on a set of times that is neither open nor connected**: if `S` survives on
`[a, b]` and on `{c}`, then `g'` is a Ricci flow on `[a, b] ∪ {c}`; its equation holds within
that set and it is locally smoothly extendible across `[a, b]`. -/
example (S : Opens (SliceManifold F t n)) {a b c : ℝ} (hab : a ≤ b)
    (hsurv : ∀ y ∈ S, Icc a b ∪ {c} ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) :
    IsRicciFlowOn (flowBoxMetric hI hIn hcompat S) (Icc a b ∪ {c}) ∧
      MetricFamilyLocallySmoothOn (flowBoxMetric hI hIn hcompat S) a b :=
  ⟨isRicciFlowOn_flowBoxMetric hI hIn hcompat S hsurv,
    metricFamilyLocallySmoothOn_flowBoxMetric hI hIn hcompat S hab fun y hy =>
      subset_union_left.trans (hsurv y hy)⟩

/-- **FB-9's consumer**: from an unscathed `P(x; A, -T⁻, T⁺)`, `T⁻, T⁺ ≥ 0`, of the regular part,
the hull gives the time interval `J`, and for every open `S` of the slice manifold inside
`B(x, A)` the flow box over `S × J` has the fields `metric := flowBoxMetric … S` with
`isRicciFlowOn` on `J`, `slice := flowBoxSlice …` with condition (2), and at `t(x)` the metric is
the restricted slice metric. -/
example (x : F.regularPart) {A Tm Tp : ℝ}
    (h : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A Tm Tp) (hm : 0 ≤ Tm)
    (hp : 0 ≤ Tp) :
    ∃ (J : Set ℝ) (hJI : J ⊆ I), J.OrdConnected ∧ ((x : F.SpaceTime).time : ℝ) ∈ J ∧
      J ∈ 𝓝[I] ((x : F.SpaceTime).time : ℝ) ∧
      Ioo (((x : F.SpaceTime).time : ℝ) - Tm) (((x : F.SpaceTime).time : ℝ) + Tp) ∩ I ⊆ J ∧
      ∀ S : Opens (SliceManifold F ((x : F.SpaceTime).time : ℝ) n),
        (∀ y ∈ S, (y : F.regularPart) ∈ (F.regularPartSpacetime hI hIn hcompat).sliceBall x A) →
        ∃ hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
            (y : F.regularPart),
          IsRicciFlowOn (flowBoxMetric hI hIn hcompat S) J ∧
          IsOpenEmbedding (fun p : S × J =>
            (⟨⟨p.2, hJI p.2.2⟩, flowBoxSlice hI hIn hcompat S p.2 (hJI p.2.2)
              (fun y hy => hsurv y hy p.2.2) p.1⟩ : F.SpaceTime)) ∧
          flowBoxMetric hI hIn hcompat S ((x : F.SpaceTime).time : ℝ) =
            (SliceManifold.metric F ((x : F.SpaceTime).time : ℝ) n).restrictOpen S := by
  obtain ⟨J, hJc, hJI, hJ, htJ, hJt, hwin, hsurv⟩ := h.exists_flowBoxTimes hm hp
  refine ⟨J, hJI, hJc, htJ, hJt, hwin, fun S hS => ?_⟩
  have hsurvS : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart) := fun y hy => hsurv _ (hS y hy)
  exact ⟨hsurvS, isRicciFlowOn_flowBoxMetric hI hIn hcompat S hsurvS,
    isOpenEmbedding_flowBoxSlice hI hIn hcompat S hJI hJ hsurvS,
    flowBoxMetric_self hI hIn hcompat S⟩

/-- **The `inner_eq` clause of FB-9's local representation**: if `S` survives on `J`, then near
every `y₀ ∈ S` and every `r₀ ∈ J` there are a chart `ψ`, a neighbourhood `J₀ ⊆ J` of `r₀` in `J`,
an open `U ∋ y₀` and one `θ` with `g^ψ_r(θ a)(dθ v, dθ w) = g'_r(a)(v, w)` for all `r ∈ J₀` and
`a ∈ U`, read off `exists_inner_chart_eq_flowBoxMetric_of_subset` with `J₀ := ψ.openTimes ∩ J`. -/
example (S : Opens (SliceManifold F t n)) {J : Set ℝ}
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) (y₀ : S) {r₀ : ℝ} (hr₀ : r₀ ∈ J) :
    ∃ (ψ : F.RegularChart) (J₀ : Set ℝ) (U : Set S) (θ : S → ψ.Carrier),
      J₀ ⊆ J ∧ J₀ ∈ 𝓝[J] r₀ ∧ IsOpen U ∧ y₀ ∈ U ∧
      ∀ r ∈ J₀, ∀ a ∈ U, ∀ v w : TangentSpace (𝓡 n) a,
        (ψ.metric r).inner (θ a) (mfderiv (𝓡 n) (𝓡 ψ.dim) θ a v)
            (mfderiv (𝓡 n) (𝓡 ψ.dim) θ a w) =
          (flowBoxMetric hI hIn hcompat S r).inner a v w := by
  obtain ⟨ψ, -, V, θ, hVo, hy₀V, -, -, hJ₀, hinner⟩ :=
    exists_inner_chart_eq_flowBoxMetric_of_subset hI hIn hcompat S hsurv y₀ hr₀
  exact ⟨ψ, ψ.openTimes ∩ J, V, θ, inter_subset_right, hJ₀, hVo, hy₀V, hinner⟩

/-- **The equation and the traced equation at interior times**: on the hull's interior, the
flow-box metric satisfies the two-sided equation and is a super Ricci flow. -/
example (S : Opens (SliceManifold F t n)) {J : Set ℝ}
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) {s : ℝ} (hs : s ∈ interior J) (y : S) (v w : TangentSpace (𝓡 n) y) :
    HasDerivAt (fun r => (flowBoxMetric hI hIn hcompat S r).inner y v w)
        (-2 * ricciTensor (flowBoxMetric hI hIn hcompat S s) y v w) s ∧
      IsSuperRicciFlowOn (flowBoxMetric hI hIn hcompat S) J :=
  ⟨(isRicciFlowOn_flowBoxMetric hI hIn hcompat S hsurv).hasDerivAt hs y v w,
    (isRicciFlowOn_flowBoxMetric hI hIn hcompat S hsurv).isSuperRicciFlowOn⟩

end Bamler.MetricFlow.SliceManifold

namespace RicciFlow.Geometry.Metric.Family

/-! ### The generic lemmas on a fixed family -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The degenerate slab and the chart Gram criterion on a constant family**: the constant family
of a smooth metric is locally smoothly extendible on `[0, 0]` and, through the chart Gram
coefficients of its pullback by the identity, on `[0, 1]`. -/
example (g : SmoothRiemannianMetric I M) :
    MetricFamilyLocallySmoothOn (fun _ : ℝ => g) 0 0 ∧
      MetricFamilyLocallySmoothOn (fun _ : ℝ => g) 0 1 := by
  refine ⟨metricFamilyLocallySmoothOn_self _ 0,
    metricFamilyLocallySmoothOn_of_chartGramMatrix _ zero_le_one fun x₀ i j p hp => ?_⟩
  exact chartGramMatrix_contMDiffWithinAt_of_eventually_pullback_inner (fun _ : ℝ => g) univ
    (g.contMDiff.comp contMDiff_snd).contMDiffOn (fun _ : ℝ => g) (Icc 0 1) (f := id)
    contMDiffAt_id hp.1 (Eventually.of_forall fun _ => mem_univ _)
    (Eventually.of_forall fun q v w => by rw [mfderiv_id]; rfl) x₀ i j hp.2

end RicciFlow.Geometry.Metric.Family

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- The Ricci flow spacetime `R` of the regular part of `sphereFlow`, in this file. -/
local notation "𝓡ₛ" =>
  sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow

/-- The flow-box metric of the sphere flow, in this file. -/
local notation "𝓖" => SliceManifold.flowBoxMetric ordConnected_Iio nontrivial_Iio_zero
  compatible_sphereFlow

/-- **On the sphere, the flow-box metric is the pullback of the shrinking round metric through
the identity chart.** For every open `S` of a slice manifold of the sphere flow and every
`y₀ ∈ S`, there are an open `V ∋ y₀` and a local diffeomorphism `θ : S → S²` on `V`, independent
of the time, with `g'_r = θ^* g^{sphereChart}_r = θ^*(|r| g₀)` on `V` for every `r < 0`. -/
example {t : ℝ} (S : Opens (SliceManifold sphereFlow t sphereChart.dim)) (y₀ : S) :
    ∃ (V : Set S) (θ : S → sphereChart.Carrier), IsOpen V ∧ y₀ ∈ V ∧
      IsLocalDiffeomorphOn (𝓡 sphereChart.dim) (𝓡 sphereChart.dim) ∞ θ V ∧
      ∀ r < 0, ∀ y ∈ V, ∀ v w : TangentSpace (𝓡 sphereChart.dim) y,
        (𝓖 S r).inner y v w =
          (sphereChart.metric r).inner (θ y) (mfderiv (𝓡 sphereChart.dim) (𝓡 sphereChart.dim) θ y v)
            (mfderiv (𝓡 sphereChart.dim) (𝓡 sphereChart.dim) θ y w) ∧
        (𝓖 S r).inner y v w =
          -r * metric.inner (θ y) (mfderiv (𝓡 sphereChart.dim) (𝓡 sphereChart.dim) θ y v)
            (mfderiv (𝓡 sphereChart.dim) (𝓡 sphereChart.dim) θ y w) := by
  have ht := SliceManifold.mem_survivalTimes_self ordConnected_Iio nontrivial_Iio_zero
    compatible_sphereFlow (y₀ : SliceManifold sphereFlow t sphereChart.dim)
  obtain ⟨-, hn, V, θ, hVo, hy₀V, hθ, -, -, hΦ⟩ :=
    SliceManifold.exists_flowBoxMap_eq_toSliceManifold_of_mem_range ordConnected_Iio
      nontrivial_Iio_zero compatible_sphereFlow y₀ ht sphereChart (mem_range_sphereChart _)
  refine ⟨V, θ, hVo, hy₀V, hθ, fun r hr y hy v w => ?_⟩
  have hrψ : r ∈ sphereChart.openTimes := mem_openTimes_sphereChart ⟨r, hr⟩
  have hrS : ∀ z ∈ S, r ∈ (𝓡ₛ).survivalTimes (z : sphereFlow.regularPart) :=
    fun z _ => mem_survivalTimes_sphereFlow _ hr
  have h := SliceManifold.inner_flowBoxMetric_eq_of_eventuallyEq ordConnected_Iio
    nontrivial_Iio_zero compatible_sphereFlow S hrS hrψ hn
    (by filter_upwards [hVo.mem_nhds hy] with z hz using hΦ r hrψ hrS z hz)
    ((hθ ⟨y, hy⟩).contMDiffAt.mdifferentiableAt (by simp)) v w
  exact ⟨h, h.trans (flow_inner hr _ _ _)⟩

/-- **On the sphere, the flow-box metric of any open set of any slice manifold is a Ricci flow on
all of `(-∞, 0)`** (every point survives until every negative time). -/
example {t : ℝ} (S : Opens (SliceManifold sphereFlow t sphereChart.dim)) :
    IsRicciFlowOn (𝓖 S) (Iio 0) :=
  SliceManifold.isRicciFlowOn_flowBoxMetric _ _ _ S fun _ _ _ hr =>
    mem_survivalTimes_sphereFlow _ hr

/-- **On the sphere, over the slice ball and the hull of an open window**: for `A > 0` and
`T⁻, T⁺ ≥ 0`, the carrier `S = B(x, A)` contains `x`, the hull `J` contains `t(x)` and the open
window, and the flow-box metric is a Ricci flow on `J` with `g'_{t(x)} = g_{t(x)}|_S`. -/
example (x : sphereFlow.regularPart) {A Tm Tp : ℝ} (hA : 0 < A) (hm : 0 ≤ Tm) (hp : 0 ≤ Tp) :
    ∃ (S : Opens (SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ)
      sphereChart.dim)) (y₀ : S),
      ((y₀ : SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ) sphereChart.dim) :
        sphereFlow.regularPart) = x ∧
      ∃ J : Set ℝ, ((x : sphereFlow.SpaceTime).time : ℝ) ∈ J ∧
        Ioo (((x : sphereFlow.SpaceTime).time : ℝ) - Tm)
          (((x : sphereFlow.SpaceTime).time : ℝ) + Tp) ∩ Iio 0 ⊆ J ∧
        IsRicciFlowOn (𝓖 S) J ∧
        𝓖 S ((x : sphereFlow.SpaceTime).time : ℝ) =
          (SliceManifold.metric sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ)
            sphereChart.dim).restrictOpen S := by
  obtain ⟨J, -, -, -, htJ, -, hwin, hsurv⟩ :=
    (isUnscathed_sphereFlow x A Tm Tp).exists_flowBoxTimes hm hp
  let S : Opens (SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ)
      sphereChart.dim) :=
    ⟨SliceManifold.val ⁻¹' (𝓡ₛ).sliceBall x A,
      SliceManifold.isOpen_preimage_sliceBall ordConnected_Iio nontrivial_Iio_zero
        compatible_sphereFlow x A⟩
  let y₀ : SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ) sphereChart.dim :=
    ⟨x, rfl, sphereChart, rfl, mem_range_sphereChart x⟩
  exact ⟨S, ⟨y₀, (𝓡ₛ).mem_sliceBall_self hA⟩, rfl, J, htJ, hwin,
    SliceManifold.isRicciFlowOn_flowBoxMetric _ _ _ S fun y hy => hsurv _ hy,
    SliceManifold.flowBoxMetric_self _ _ _ S⟩

/-- The identity chart of the sphere flow over `(-2, 0)`, in this file. -/
local notation "𝓑" =>
  sphereChartOn (Ioo (-2) 0) Ioo_subset_Iio_self ordConnected_Ioo isOpen_Ioo

/-- **The Ricci flow equation read through a chart other than the base chart** (multi-chart
check). Let `S` be an open set of the slice manifold of the sphere flow at time `-3` and
`y₀ ∈ S`. The chart `𝓑 = sphereChartOn (-2, 0)` misses the base time `-3`, so it is not the base
chart `regularChartAt y₀`. Still, on an open `V ∋ y₀` and with one map `θ`, the flow-box metric
satisfies `∂_r g'_r(y)(v, w) = -2 Ric(g^𝓑_s)(θ y)(dθ v, dθ w)` at every `s ∈ (-2, 0)`. -/
example (S : Opens (SliceManifold sphereFlow (-3) sphereChart.dim)) (y₀ : S) :
    (y₀ : SliceManifold sphereFlow (-3) sphereChart.dim).regularChartAt ≠ 𝓑 ∧
      ∃ (V : Set S) (θ : S → (𝓑).Carrier), IsOpen V ∧ y₀ ∈ V ∧
        ∀ s ∈ Ioo (-2 : ℝ) 0, ∀ y ∈ V, ∀ v w : TangentSpace (𝓡 sphereChart.dim) y,
          HasDerivAt (fun r => (𝓖 S r).inner y v w)
            (-2 * ricciTensor ((𝓑).metric s) (θ y) (mfderiv (𝓡 sphereChart.dim) (𝓡 (𝓑).dim) θ y v)
              (mfderiv (𝓡 sphereChart.dim) (𝓡 (𝓑).dim) θ y w)) s := by
  have h3 : (-3 : ℝ) ∉ (𝓑).times := fun h => by
    have h' : (-3 : ℝ) ∈ Ioo (-2 : ℝ) 0 := h
    linarith [h'.1]
  have hmemB : ∀ s ∈ Ioo (-2 : ℝ) 0, s ∈ (𝓑).openTimes := fun s hs =>
    ⟨hs, mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)⟩
  have hr₀ : (-1 / 2 : ℝ) ∈ (𝓡ₛ).survivalTimes
      ((y₀ : SliceManifold sphereFlow (-3) sphereChart.dim) : sphereFlow.regularPart) :=
    mem_survivalTimes_sphereFlow _ (by norm_num)
  have hψ : (𝓡ₛ).survivalPoint
      ((y₀ : SliceManifold sphereFlow (-3) sphereChart.dim) : sphereFlow.regularPart) (-1 / 2) ∈
        range (𝓑).toRegularPartChart := by
    have ht := (𝓡ₛ).time_survivalPoint hr₀
    revert ht
    generalize (𝓡ₛ).survivalPoint
      ((y₀ : SliceManifold sphereFlow (-3) sphereChart.dim) : sphereFlow.regularPart) (-1 / 2) = z
    rintro ht
    obtain ⟨⟨s, q⟩, hz⟩ := z
    have hs : (s : ℝ) ∈ (𝓑).openTimes := by
      have ht' : (s : ℝ) = -1 / 2 := ht
      rw [ht']
      exact hmemB _ ⟨by norm_num, by norm_num⟩
    exact ⟨(q, ⟨s, hs⟩), Subtype.ext rfl⟩
  obtain ⟨-, hn, V, θ, hVo, hy₀V, hθ, -, -, hΦ⟩ :=
    SliceManifold.exists_flowBoxMap_eq_toSliceManifold_of_mem_range ordConnected_Iio
      nontrivial_Iio_zero compatible_sphereFlow y₀ hr₀ (𝓑) hψ
  have hne : (y₀ : SliceManifold sphereFlow (-3) sphereChart.dim).regularChartAt ≠ 𝓑 := by
    intro h
    have h' := (y₀ : SliceManifold sphereFlow (-3) sphereChart.dim).mem_openTimes_regularChartAt
    rw [h] at h'
    exact h3 h'.1
  refine ⟨hne, V, θ, hVo, hy₀V, fun s hs y hy v w => ?_⟩
  have hsurv : ∀ z ∈ S, Iio (0 : ℝ) ⊆ (𝓡ₛ).survivalTimes (z : sphereFlow.regularPart) :=
    fun _ _ _ hr => mem_survivalTimes_sphereFlow _ hr
  have hsS : ∀ z ∈ S, s ∈ (𝓡ₛ).survivalTimes (z : sphereFlow.regularPart) :=
    fun z hz => hsurv z hz hs.2
  have hderiv := SliceManifold.hasDerivWithinAt_inner_flowBoxMetric ordConnected_Iio
    nontrivial_Iio_zero compatible_sphereFlow S hsurv (show s ∈ Iio (0 : ℝ) from hs.2) y v w
  rw [SliceManifold.ricciTensor_flowBoxMetric_eq_of_eventuallyEq ordConnected_Iio
    nontrivial_Iio_zero compatible_sphereFlow S hsS (hmemB s hs) hn
    (by filter_upwards [hVo.mem_nhds hy] with z hz using hΦ s (hmemB s hs) hsS z hz)
    ((hθ ⟨y, hy⟩).contMDiffAt.mdifferentiableAt (by simp))] at hderiv
  exact hderiv.hasDerivAt (Iio_mem_nhds hs.2)

end Bamler.SmoothFlow.ShrinkingRoundSphere

end
