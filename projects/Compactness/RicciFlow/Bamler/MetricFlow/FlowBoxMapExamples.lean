/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxMapSpacetime
import RicciFlow.Bamler.MetricFlow.ChartRealizationExamples
import RicciFlow.Bamler.Spacetime.FlowBoxTimes

/-!
# Checks of the flow-box map (lane FB-4)

Companion of `RicciFlow.Bamler.MetricFlow.FlowBoxMap`, `…FlowBoxMapSpacetime` and
`RicciFlow.Bamler.Spacetime.FlowBoxTimes`.

- The carrier instances of a regular chart on an open set `S` of the slice manifold: charted
  space, smooth manifold and Hausdorff by Mathlib's instances on `Opens`, σ-compact by
  `sigmaCompactSpace_opens` under `hI`, `hIn`.
- Abstract consumers of every headline: the flow-box map as a smooth open embedding and local
  diffeomorphism, the local form over an interval of times `J` (`Φ_r = ι_ψ ∘ θ` for all
  `r ∈ ψ.openTimes ∩ J ∈ 𝓝[J] r₀`), FB-5b's pullback `Φ_r^* g_r = θ^* g^ψ_r` at a point through
  `RegularChart.inner_localPullMetric_sliceMetric_of_eventuallyEq`, FB-9's carrier, time interval
  and condition (2) from an unscathed parabolic neighbourhood, and the hull at the right end of
  `I` and for `T⁻ = T⁺ = 0`.
- On the shrinking round sphere (`sphereFlow`): the flow-box map and condition (2) for the slice
  ball `B(x, A)` and the open window, with `x` itself a point of the carrier; the hull for a
  window reaching beyond the end `0` of `I = (-∞, 0)`.
- A multi-chart check (R-FB2A1 A8): the identity chart of the sphere restricted to `(-2, 0)`
  (`sphereChartOn`) is a regular chart whose interval misses the base time `-3`; the local form
  `exists_flowBoxMap_eq_toSliceManifold_of_mem_range` reads the flow-box map from time `-3` in
  this chart, across the change from the base chart `regularChartAt y₀` at time `-3`.
-/

open Set Filter Topology TopologicalSpace
open DifferentialGeometry
open RicciFlow.Geometry Bamler.MetricFlow
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow.SliceManifold

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-! ### The carrier instances on an open set of the slice manifold -/

/-- An open set of the slice manifold is a charted space on `ℝⁿ` (Mathlib's `Opens` instance). -/
example (S : Opens (SliceManifold F t n)) : ChartedSpace (EuclideanSpace ℝ (Fin n)) S :=
  inferInstance

/-- An open set of the slice manifold is a smooth manifold without boundary. -/
example (S : Opens (SliceManifold F t n)) : IsManifold (𝓡 n) ∞ S :=
  inferInstance

/-- An open set of the slice manifold is Hausdorff. -/
example (S : Opens (SliceManifold F t n)) : T2Space S :=
  inferInstance

/-- An open set of the slice manifold is σ-compact when `I` is an interval with two points. -/
example (hI : I.OrdConnected) (hIn : I.Nontrivial) (S : Opens (SliceManifold F t n)) :
    SigmaCompactSpace S :=
  sigmaCompactSpace_opens hI hIn S

variable (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-! ### Abstract consumers -/

/-- **The flow-box map is a diffeomorphism onto an open set**: a smooth injective local
diffeomorphism and an open embedding with open image, and the identity at the initial time. -/
example (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (ht : ∀ y ∈ S, t ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart)) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (flowBoxMap hI hIn hcompat S r hr) ∧
      ContMDiff (𝓡 n) (𝓡 n) ∞ (flowBoxMap hI hIn hcompat S r hr) ∧
      Function.Injective (flowBoxMap hI hIn hcompat S r hr) ∧
      IsOpenEmbedding (flowBoxMap hI hIn hcompat S r hr) ∧
      IsOpen (range (flowBoxMap hI hIn hcompat S r hr)) ∧
      ∀ y, flowBoxMap hI hIn hcompat S t ht y = y :=
  ⟨isLocalDiffeomorph_flowBoxMap hI hIn hcompat S r hr, contMDiff_flowBoxMap hI hIn hcompat S r hr,
    injective_flowBoxMap hI hIn hcompat S r hr, isOpenEmbedding_flowBoxMap hI hIn hcompat S r hr,
    isOpen_range_flowBoxMap hI hIn hcompat S r hr, flowBoxMap_self hI hIn hcompat S ht⟩

/-- **The local form over an interval of times** (the shape drafted for FB-4): if `S` survives on
`J ⊆ I` and `r₀ ∈ J`, then near `y₀` the flow-box map is `ι_ψ ∘ θ` for every time of
`ψ.openTimes ∩ J`, a neighbourhood of `r₀` in `J` (`openTimes_mem_nhdsWithin`), with one `θ`. -/
example (S : Opens (SliceManifold F t n)) {J : Set ℝ} (hJI : J ⊆ I)
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) (y₀ : S) {r₀ : ℝ} (hr₀ : r₀ ∈ J) :
    ∃ (ψ : F.RegularChart) (hn : ψ.dim = n) (V : Set S) (θ : S → ψ.Carrier),
      IsOpen V ∧ y₀ ∈ V ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 ψ.dim) ∞ θ V ∧ InjOn θ V ∧
      ψ.openTimes ∩ J ∈ 𝓝[J] r₀ ∧ ∀ r (hr : r ∈ ψ.openTimes ∩ J), ∀ y ∈ V,
        flowBoxMap hI hIn hcompat S r (fun z hz => hsurv z hz hr.2) y =
          ψ.toSliceManifold hr.1 hn (θ y) := by
  obtain ⟨ψ, hr₀ψ, hn, V, θ, hVo, hy₀V, hθ, hθinj, -, hΦ⟩ :=
    exists_flowBoxMap_eq_toSliceManifold hI hIn hcompat y₀ (hsurv _ y₀.2 hr₀)
  exact ⟨ψ, hn, V, θ, hVo, hy₀V, hθ, hθinj,
    inter_mem (nhdsWithin_mono _ hJI (ψ.openTimes_mem_nhdsWithin r₀ hr₀ψ)) self_mem_nhdsWithin,
    fun r hr y hy => hΦ r hr.1 _ y hy⟩

/-- **FB-5b's consumer**: at every `y₀ ∈ S`, the pullback `Φ_r^* g_r` of the slice metric by the
flow-box map is `θ^* g^ψ_r` for the chart `ψ` and the map `θ` of the local form. -/
example (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (y₀ : S) :
    ∃ (ψ : F.RegularChart) (_ : r ∈ ψ.openTimes) (θ : S → ψ.Carrier),
      ∀ v w : TangentSpace (𝓡 n) y₀,
        (localPullMetric (SliceManifold.metric F r n) (flowBoxMap hI hIn hcompat S r hr)
          (isLocalDiffeomorph_flowBoxMap hI hIn hcompat S r hr)).inner y₀ v w =
        (ψ.metric r).inner (θ y₀) (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y₀ v)
          (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y₀ w) := by
  obtain ⟨ψ, hrψ, hn, V, θ, hVo, hy₀V, hθ, -, -, hΦ⟩ :=
    exists_flowBoxMap_eq_toSliceManifold hI hIn hcompat y₀ (hr _ y₀.2)
  refine ⟨ψ, hrψ, θ, fun v w =>
    RegularChart.inner_localPullMetric_sliceMetric_of_eventuallyEq ψ hrψ hn _ ?_ ?_ v w⟩
  · filter_upwards [hVo.mem_nhds hy₀V] with y hy using hΦ r hrψ hr y hy
  · exact (hθ ⟨y₀, hy₀V⟩).contMDiffAt.mdifferentiableAt (by simp)

/-- **FB-9's consumer**: from an unscathed `P(x; A, -T⁻, T⁺)`, `T⁻, T⁺ ≥ 0`, of the regular part,
the hull gives the time interval `J` (relatively open in `I`, a neighbourhood of `t(x)` in `I`,
containing the open window), and for every open `S` of the slice manifold inside `B(x, A)` the
flow box over `S × J` satisfies condition (2) of a regular chart. -/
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
          IsOpenEmbedding fun p : S × J =>
            (⟨⟨p.2, hJI p.2.2⟩, flowBoxSlice hI hIn hcompat S p.2 (hJI p.2.2)
              (fun y hy => hsurv y hy p.2.2) p.1⟩ : F.SpaceTime) := by
  obtain ⟨J, hJc, hJI, hJ, htJ, hJt, hwin, hsurv⟩ := h.exists_flowBoxTimes hm hp
  exact ⟨J, hJI, hJc, htJ, hJt, hwin, fun S hS =>
    ⟨fun y hy => hsurv _ (hS y hy), isOpenEmbedding_flowBoxSlice hI hIn hcompat S hJI hJ _⟩⟩

/-- The carrier of FB-9: the slice ball `B(x, A)` read in the slice manifold is open. -/
example (x : F.regularPart) (A : ℝ) :
    ∃ S : Opens (SliceManifold F ((x : F.SpaceTime).time : ℝ) n),
      (S : Set (SliceManifold F ((x : F.SpaceTime).time : ℝ) n)) =
        val ⁻¹' (F.regularPartSpacetime hI hIn hcompat).sliceBall x A :=
  ⟨⟨_, isOpen_preimage_sliceBall hI hIn hcompat x A⟩, rfl⟩

/-- At the initial time the flow-box slice map is the slice cast of the inclusion. -/
example (S : Opens (SliceManifold F t n)) (htI : t ∈ I)
    (ht : ∀ y ∈ S, t ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (y : S) : flowBoxSlice hI hIn hcompat S t htI ht y = toSlice htI (y : SliceManifold F t n) :=
  congrArg (toSlice htI) (flowBoxMap_self hI hIn hcompat S ht y)

end Bamler.MetricFlow.SliceManifold

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)

/-- **The hull at the right end of `I`**: if `t(x) = max I` and `P(x; A, -T⁻, 0)` is unscathed,
the time interval lies before `t(x)`, is a neighbourhood of `t(x)` in `I`, and contains the
half-open window `(t - T⁻, t] ∩ I` (the open window misses `t`, the hull does not). -/
example {x : 𝓜} {A Tm : ℝ} (h : 𝓢.IsUnscathed x A Tm 0) (hm : 0 ≤ Tm)
    (hmax : IsGreatest I (𝓢.time x)) :
    ∃ J : Set ℝ, J ⊆ Iic (𝓢.time x) ∧ J ∈ 𝓝[I] (𝓢.time x) ∧
      Ioc (𝓢.time x - Tm) (𝓢.time x) ∩ I ⊆ J ∧ ∀ z ∈ 𝓢.sliceBall x A, J ⊆ 𝓢.survivalTimes z := by
  obtain ⟨J, -, hJI, -, htJ, hJt, hwin, hsurv⟩ := h.exists_flowBoxTimes hm le_rfl
  refine ⟨J, fun r hr => hmax.2 (hJI hr), hJt, ?_, hsurv⟩
  rintro r ⟨⟨hr₁, hr₂⟩, hrI⟩
  rcases hr₂.lt_or_eq with hlt | rfl
  · exact hwin ⟨⟨hr₁, by linarith⟩, hrI⟩
  · exact htJ

/-- **The hull for `T⁻ = T⁺ = 0`**: the window is empty, the hull is still a relatively open
interval and a neighbourhood of `t(x)` in `I` on which `B(x, A)` survives. -/
example {x : 𝓜} {A : ℝ} (h : 𝓢.IsUnscathed x A 0 0) :
    ∃ J : Set ℝ, J.OrdConnected ∧ J ⊆ I ∧ (∀ r ∈ J, J ∈ 𝓝[I] r) ∧ 𝓢.time x ∈ J ∧
      J ∈ 𝓝[I] (𝓢.time x) ∧ ∀ z ∈ 𝓢.sliceBall x A, J ⊆ 𝓢.survivalTimes z := by
  obtain ⟨J, h₁, h₂, h₃, h₄, h₅, -, h₇⟩ := h.exists_flowBoxTimes le_rfl le_rfl
  exact ⟨J, h₁, h₂, h₃, h₄, h₅, h₇⟩

end RicciFlow.Geometry.RicciFlowSpacetime

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- The Ricci flow spacetime `R` of the regular part of `sphereFlow`, in this file. -/
local notation "𝓡ₛ" =>
  sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow

/-- **Every point of the regular part of the sphere flow survives until every time of `I`**
(from `isUnscathed_sphereFlow` with the window `[t - |t - r|, t + |t - r|]`). -/
theorem mem_survivalTimes_sphereFlow (z : sphereFlow.regularPart) {r : ℝ} (hr : r < 0) :
    r ∈ (𝓡ₛ).survivalTimes z := by
  have h := (isUnscathed_sphereFlow z 1 |(𝓡ₛ).time z - r| |(𝓡ₛ).time z - r|).2 z
    ((𝓡ₛ).mem_sliceBall_self one_pos)
  exact h ⟨⟨by linarith [le_abs_self ((𝓡ₛ).time z - r)],
    by linarith [neg_le_abs ((𝓡ₛ).time z - r)]⟩, hr⟩

/-- Every point of the regular part of the sphere flow is a point of the slice manifold of
dimension `2` at its time: it lies in the range of the identity chart. -/
theorem mem_range_sphereChart (z : sphereFlow.regularPart) :
    z ∈ range sphereChart.toRegularPartChart := by
  obtain ⟨⟨s, q⟩, hz⟩ := z
  exact ⟨(q, ⟨s, mem_openTimes_sphereChart s⟩), Subtype.ext rfl⟩

/-- **The flow-box map and condition (2) on the sphere, over a slice ball and its open window.**
For `A > 0` and `T⁻, T⁺ ≥ 0`, the carrier `S = B(x, A)` of the slice manifold contains `x`; the
hull `J` of `P(x; A, -T⁻, T⁺)` contains `t(x)` and the open window, the flow box over `S × J`
satisfies condition (2), and every flow-box map `Φ_r`, `r ∈ J`, is an open embedding and a local
diffeomorphism. -/
example (x : sphereFlow.regularPart) {A Tm Tp : ℝ} (hA : 0 < A) (hm : 0 ≤ Tm) (hp : 0 ≤ Tp) :
    ∃ (S : Opens (SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ)
      sphereChart.dim)) (y₀ : S),
      ((y₀ : SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ) sphereChart.dim) :
        sphereFlow.regularPart) = x ∧
      ∃ (J : Set ℝ) (hJI : J ⊆ Iio 0), ((x : sphereFlow.SpaceTime).time : ℝ) ∈ J ∧
        Ioo (((x : sphereFlow.SpaceTime).time : ℝ) - Tm)
          (((x : sphereFlow.SpaceTime).time : ℝ) + Tp) ∩ Iio 0 ⊆ J ∧
        ∃ hsurv : ∀ y ∈ S, J ⊆ (𝓡ₛ).survivalTimes (y : sphereFlow.regularPart),
          IsOpenEmbedding (fun p : S × J =>
            (⟨⟨p.2, hJI p.2.2⟩, SliceManifold.flowBoxSlice ordConnected_Iio nontrivial_Iio_zero
              compatible_sphereFlow S p.2 (hJI p.2.2) (fun y hy => hsurv y hy p.2.2) p.1⟩ :
              sphereFlow.SpaceTime)) ∧
          ∀ r (hr : r ∈ J),
            IsOpenEmbedding (SliceManifold.flowBoxMap ordConnected_Iio nontrivial_Iio_zero
              compatible_sphereFlow S r fun y hy => hsurv y hy hr) ∧
            IsLocalDiffeomorph (𝓡 sphereChart.dim) (𝓡 sphereChart.dim) ∞
              (SliceManifold.flowBoxMap ordConnected_Iio nontrivial_Iio_zero
                compatible_sphereFlow S r fun y hy => hsurv y hy hr) := by
  obtain ⟨J, -, hJI, hJ, htJ, -, hwin, hsurv⟩ :=
    (isUnscathed_sphereFlow x A Tm Tp).exists_flowBoxTimes hm hp
  let S : Opens (SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ)
      sphereChart.dim) :=
    ⟨SliceManifold.val ⁻¹' (𝓡ₛ).sliceBall x A,
      SliceManifold.isOpen_preimage_sliceBall ordConnected_Iio nontrivial_Iio_zero
        compatible_sphereFlow x A⟩
  let y₀ : SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ) sphereChart.dim :=
    ⟨x, rfl, sphereChart, rfl, mem_range_sphereChart x⟩
  have hsurvS : ∀ y ∈ S, J ⊆ (𝓡ₛ).survivalTimes (y : sphereFlow.regularPart) :=
    fun y hy => hsurv _ hy
  exact ⟨S, ⟨y₀, (𝓡ₛ).mem_sliceBall_self hA⟩, rfl, J, hJI, htJ, hwin, hsurvS,
    SliceManifold.isOpenEmbedding_flowBoxSlice _ _ _ S hJI hJ hsurvS, fun r hr =>
      ⟨SliceManifold.isOpenEmbedding_flowBoxMap _ _ _ S r _,
        SliceManifold.isLocalDiffeomorph_flowBoxMap _ _ _ S r _⟩⟩

/-- **The hull on the sphere for a window reaching beyond the end of `I`**: for
`P(x; A, -1, 1 - t)`, `t = t(x) < 0`, the window `(t - 1, 1) ∩ (-∞, 0)` is `(t - 1, 0)`, and the
hull contains it, lies in `(-∞, 0)` and is a neighbourhood of `t` there. -/
example (x : sphereFlow.regularPart) (A : ℝ) :
    ∃ J : Set ℝ, J ⊆ Iio 0 ∧ J ∈ 𝓝[Iio 0] ((𝓡ₛ).time x) ∧
      Ioo ((𝓡ₛ).time x - 1) 0 ⊆ J ∧ ∀ z ∈ (𝓡ₛ).sliceBall x A, J ⊆ (𝓡ₛ).survivalTimes z := by
  have htx : (𝓡ₛ).time x < 0 := (𝓡ₛ).time_mem x
  obtain ⟨J, -, hJI, -, -, hJt, hwin, hsurv⟩ :=
    (isUnscathed_sphereFlow x A 1 (1 - (𝓡ₛ).time x)).exists_flowBoxTimes zero_le_one
      (by linarith)
  exact ⟨J, hJI, hJt, fun r hr => hwin ⟨⟨hr.1, by linarith [hr.2]⟩, hr.2⟩, hsurv⟩

/-- **The identity chart of the sphere flow over an open subinterval `T` of `(-∞, 0)`**: the same
carrier, metrics and slice maps as `sphereChart`, with time interval `T`. A second regular chart of
the sphere flow, for the multi-chart check of the flow-box map. -/
def sphereChartOn (T : Set ℝ) (hT : T ⊆ Iio 0) (hTc : T.OrdConnected) (hTo : IsOpen T) :
    sphereFlow.RegularChart where
  dim := sphereChart.dim
  Carrier := sphereChart.Carrier
  times := T
  ordConnected_times := hTc
  times_subset := hT
  metric := sphereChart.metric
  isRicciFlowOn := sphereChart.isRicciFlowOn.mono hT
  slice s := sphereChart.slice ⟨s, hT s.2⟩
  isOpenEmbedding := sphereChart.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap
      (IsOpenEmbedding.inclusion hT (hTo.preimage continuous_subtype_val)))
  localIsometry s := sphereChart.localIsometry ⟨s, hT s.2⟩
  heat J hJ := sphereChart.heat J (hJ.trans hT)
  conjugate J hJ := sphereChart.conjugate J (hJ.trans hT)

/-- The identity chart of the sphere flow over `(-2, 0)`, in this file. -/
local notation "𝓑" =>
  sphereChartOn (Ioo (-2) 0) Ioo_subset_Iio_self ordConnected_Ioo isOpen_Ioo

/-- **The local form across a change of chart** (R-FB2A1 A8). Let `S` be any open set of the
slice manifold of the sphere flow at time `-3` and `y₀ ∈ S`. The chart `𝓑 = sphereChartOn (-2, 0)`
does not contain the base time `-3`, so it differs from the base chart `regularChartAt y₀`; still,
on an open `V ∋ y₀`, the flow-box map from time `-3` to every time `r ∈ (-2, 0)` is `ι_𝓑 ∘ θ` for
one injective local diffeomorphism `θ`. -/
example (S : Opens (SliceManifold sphereFlow (-3) sphereChart.dim)) (y₀ : S) :
    (-3 : ℝ) ∉ (𝓑).times ∧
      (y₀ : SliceManifold sphereFlow (-3) sphereChart.dim).regularChartAt ≠ 𝓑 ∧
      ∃ (hn : (𝓑).dim = sphereChart.dim) (V : Set S) (θ : S → (𝓑).Carrier),
        IsOpen V ∧ y₀ ∈ V ∧ IsLocalDiffeomorphOn (𝓡 sphereChart.dim) (𝓡 (𝓑).dim) ∞ θ V ∧
        InjOn θ V ∧ ∀ r (hr : r ∈ (𝓑).openTimes), ∀ y ∈ V,
          SliceManifold.flowBoxMap ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow S r
            (fun _ _ => mem_survivalTimes_sphereFlow _ (show r ∈ Ioo (-2 : ℝ) 0 from hr.1).2) y =
            (𝓑).toSliceManifold hr hn (θ y) := by
  have h3 : (-3 : ℝ) ∉ (𝓑).times := fun h => by
    have h' : (-3 : ℝ) ∈ Ioo (-2 : ℝ) 0 := h
    linarith [h'.1]
  have hr₀ : (-1 / 2 : ℝ) ∈ (𝓡ₛ).survivalTimes
      ((y₀ : SliceManifold sphereFlow (-3) sphereChart.dim) : sphereFlow.regularPart) :=
    mem_survivalTimes_sphereFlow _ (by norm_num)
  have hmem : (-1 / 2 : ℝ) ∈ (𝓑).openTimes :=
    ⟨⟨by norm_num, by norm_num⟩,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)⟩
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
      exact hmem
    exact ⟨(q, ⟨s, hs⟩), Subtype.ext rfl⟩
  obtain ⟨-, hn, V, θ, hVo, hy₀V, hθ, hθinj, -, hΦ⟩ :=
    SliceManifold.exists_flowBoxMap_eq_toSliceManifold_of_mem_range ordConnected_Iio
      nontrivial_Iio_zero compatible_sphereFlow y₀ hr₀ (𝓑) hψ
  have hne : (y₀ : SliceManifold sphereFlow (-3) sphereChart.dim).regularChartAt ≠ 𝓑 := by
    intro h
    have h' := (y₀ : SliceManifold sphereFlow (-3) sphereChart.dim).mem_openTimes_regularChartAt
    rw [h] at h'
    exact h3 h'.1
  exact ⟨h3, hne, hn, V, θ, hVo, hy₀V, hθ, hθinj, fun r hr y hy => hΦ r hr _ y hy⟩

end Bamler.SmoothFlow.ShrinkingRoundSphere

end
