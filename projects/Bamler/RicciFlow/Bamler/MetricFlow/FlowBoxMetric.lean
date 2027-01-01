/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxMap
import RicciFlow.Bamler.MetricFlow.SliceMetric
import RicciFlow.Geometry.RicciFlow
import RicciFlow.Geometry.Metric.Family.OpenPullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-!
# The pulled-back Ricci flow on the flow box

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11 and Theorem 9.12(a). Lane FB-5b of the flow-box plan (scout S-FLOWBOX) toward the
named hypothesis `UnscathedChartRealizationK` (`Bamler.MetricFlow.ChartRealization`).

Let `𝓢 = F.regularPartSpacetime hI hIn hcompat`, `S` an open set of the slice manifold
`SliceManifold F t n` (IC-50), and for a time `r` until which every point of `S` survives let
`Φ_r : S → SliceManifold F r n` be the flow-box map (IC-54) and `g_r = SliceManifold.metric F r n`
the slice metric (IC-51). The metric of the flow box at time `r` is `g'_r = Φ_r^* g_r`.

## Main definitions

- `SliceManifold.flowBoxMetric hI hIn hcompat S r`: `g'_r = Φ_r^* g_r` (DG's `localPullMetric`
  along the local diffeomorphism `Φ_r`) when every point of `S` survives until `r`, and `g'_t`
  otherwise (every point of `S` survives until its own time `t`).

## Main results

- `flowBoxMetric_eq`, `inner_flowBoxMetric`: `g'_r = Φ_r^* g_r`, so `Φ_r` is a local isometry from
  `(S, g'_r)` onto its open image; `flowBoxMetric_of_not_forall`: the default `g'_t`;
  `flowBoxMetric_self`: `g'_t` is the slice metric restricted to `S`.
- `inner_flowBoxMetric_eq_of_eventuallyEq` and `exists_inner_flowBoxMetric_eq_chart` (**chart
  form**): where `Φ_r = ι_ψ ∘ θ` near `y`, `g'_r = θ^* g^ψ_r` at `y`; near every `y₀` one `θ` serves
  every time of `ψ.openTimes` at which `S` survives.
- `exists_inner_chart_eq_flowBoxMetric_of_subset`: the chart form over a set `J` of survival
  times, with `ψ.openTimes ∩ J ∈ 𝓝[J] r₀` (the `inner_eq` shape of FB-9's local representation).
- `RegularChart.ricciTensor_sliceMetric_toSliceManifold`,
  `RegularChart.ricciTensor_sliceMetric_mfderiv_of_eventuallyEq`, `ricciTensor_flowBoxMetric`,
  `ricciTensor_flowBoxMetric_eq_of_eventuallyEq` (**Ricci naturality**): along slice maps and
  along `Φ_r`, from DG's `ricciTensor_localPull`.
- `hasDerivWithinAt_inner_flowBoxMetric`: the Ricci flow equation `∂_r g' = -2 Ric(g')` within
  any set `J` of times on which `S` survives.
- `chartGramMatrix_flowBoxMetric_contMDiffOn`, `metricFamilyLocallySmoothOn_flowBoxMetric`: local
  smooth extendibility across every slab `[c, d]` on which `S` survives.
- `isRicciFlowOn_flowBoxMetric`: `IsRicciFlowOn (flowBoxMetric hI hIn hcompat S) J` for **every**
  set `J` of times on which every point of `S` survives (no openness or connectedness of `J`).

## Proof

Near `(y, s)`, the local form of IC-54 (`exists_flowBoxMap_eq_toSliceManifold`) gives a chart `ψ`
with `s ∈ ψ.openTimes`, an open `V ∋ y` and `θ`, a local diffeomorphism on `V`, with
`Φ_r = ι_ψ ∘ θ` on `V` for every `r ∈ ψ.openTimes` at which `S` survives. Then `g'_r = θ^* g^ψ_r`
on `V` (IC-51), and `Ric(g'_s)(v, w) = Ric(g^ψ_s)(dθ v, dθ w)`. The equation is `ψ`'s, read along
`θ`, transferred from derivatives within `ψ.times` to derivatives within `J` because
`ψ.openTimes ∈ 𝓝[J] s` (`J ⊆ I'_y ⊆ I`). Local smoothness is read off chart Gram coefficients
within the closed slab (`OpenPullback`), on a sub-slab `[c', d'] ⊆ ψ.times` that is a
neighbourhood of `s` in `[c, d]`.
-/

open Set Filter Topology TopologicalSpace Bundle Metric
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

namespace RegularChart

/-- **Ricci naturality along a slice map**: the Ricci tensor of the slice metric read through the
slice map `ι_φ` of an admissible regular chart is the Ricci tensor of the chart metric `g'_{φ,t}`
(DG's `ricciTensor_localPull` with `ι_φ^* g_t = g'_{φ,t}`). -/
theorem ricciTensor_sliceMetric_toSliceManifold (φ : F.RegularChart) (ht : t ∈ φ.openTimes)
    (hn : φ.dim = n) (a : φ.Carrier) (v w : TangentSpace (𝓡 φ.dim) a) :
    ricciTensor (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a)
      (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a v)
      (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a w) =
        ricciTensor (φ.metric t) a v w := by
  have h := ricciTensor_localPull (SliceManifold.metric F t n) (φ.toSliceManifold ht hn)
    (φ.isLocalDiffeomorph_toSliceManifold ht hn) a v w
  rw [φ.localPullMetric_sliceMetric ht hn] at h
  exact h.symm

section Factor

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M]

/-- **Ricci naturality for a map that factors locally through a slice map**: if `f = ι_ψ ∘ θ`
near `x` and `θ` is differentiable at `x`, the Ricci tensor of the slice metric at `f x` read
through `df` is the Ricci tensor of `g'_{ψ,t}` at `θ x` read through `dθ`. -/
theorem ricciTensor_sliceMetric_mfderiv_of_eventuallyEq (ψ : F.RegularChart)
    (ht : t ∈ ψ.openTimes) (hn : ψ.dim = n) {f : M → SliceManifold F t n} {θ : M → ψ.Carrier}
    {x : M} (hfθ : f =ᶠ[𝓝 x] ψ.toSliceManifold ht hn ∘ θ)
    (hθ : MDifferentiableAt I' (𝓡 ψ.dim) θ x) (v w : TangentSpace I' x) :
    ricciTensor (SliceManifold.metric F t n) (f x) (mfderiv I' (𝓡 n) f x v)
      (mfderiv I' (𝓡 n) f x w) =
        ricciTensor (ψ.metric t) (θ x) (mfderiv I' (𝓡 ψ.dim) θ x v)
          (mfderiv I' (𝓡 ψ.dim) θ x w) := by
  have hx : ψ.toSliceManifold ht hn (θ x) = f x := hfθ.eq_of_nhds.symm
  have hD : ∀ v : TangentSpace I' x, mfderiv I' (𝓡 n) f x v =
      mfderiv (𝓡 ψ.dim) (𝓡 n) (ψ.toSliceManifold ht hn) (θ x) (mfderiv I' (𝓡 ψ.dim) θ x v) := by
    intro v
    rw [hfθ.mfderiv_eq, mfderiv_comp x
      ((ψ.contMDiff_toSliceManifold ht hn).mdifferentiableAt (by simp)) hθ]
    rfl
  rw [← ψ.ricciTensor_sliceMetric_toSliceManifold ht hn (θ x), ← hD, ← hD, hx]

end Factor

end RegularChart

namespace SliceManifold

variable (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **Every point of the slice manifold at time `t` survives until `t`.** -/
theorem mem_survivalTimes_self (y : SliceManifold F t n) :
    t ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart) := by
  have h := (F.regularPartSpacetime hI hIn hcompat).time_mem_survivalTimes (y : F.regularPart)
  rwa [show (F.regularPartSpacetime hI hIn hcompat).time (y : F.regularPart) = t from
    y.time_val] at h

/-- **The metric of the flow box** (lane FB-5b): for a time `r` until which every point of the
open set `S` survives, `g'_r = Φ_r^* g_r`, the slice metric at time `r` pulled back by the
flow-box map (DG's `localPullMetric` along the local diffeomorphism `Φ_r`); for other times, the
default `g'_t` (every point of `S` survives until `t`). -/
def flowBoxMetric (S : Opens (SliceManifold F t n)) (r : ℝ) : SmoothRiemannianMetric (𝓡 n) S :=
  haveI := Classical.propDecidable
    (∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
  if hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart) then
    localPullMetric (SliceManifold.metric F r n) (flowBoxMap hI hIn hcompat S r hr)
      (isLocalDiffeomorph_flowBoxMap hI hIn hcompat S r hr)
  else
    localPullMetric (SliceManifold.metric F t n)
      (flowBoxMap hI hIn hcompat S t fun y _ => mem_survivalTimes_self hI hIn hcompat y)
      (isLocalDiffeomorph_flowBoxMap hI hIn hcompat S t fun y _ =>
        mem_survivalTimes_self hI hIn hcompat y)

/-- **The metric of the flow box at a survival time** is `Φ_r^* g_r`. -/
theorem flowBoxMetric_eq (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart)) :
    flowBoxMetric hI hIn hcompat S r =
      localPullMetric (SliceManifold.metric F r n) (flowBoxMap hI hIn hcompat S r hr)
        (isLocalDiffeomorph_flowBoxMap hI hIn hcompat S r hr) := by
  rw [flowBoxMetric, dite_eq_left hr]

/-- **The default**: at a time until which some point of `S` does not survive, the metric of the
flow box is `g'_t`. -/
theorem flowBoxMetric_of_not_forall (S : Opens (SliceManifold F t n)) {r : ℝ}
    (hr : ¬ ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) :
    flowBoxMetric hI hIn hcompat S r = flowBoxMetric hI hIn hcompat S t := by
  rw [flowBoxMetric, dite_eq_right hr,
    flowBoxMetric_eq hI hIn hcompat S t fun y _ => mem_survivalTimes_self hI hIn hcompat y]

/-- **`Φ_r` is a local isometry** from `(S, g'_r)` onto its image:
`g'_r(y)(v, w) = g_r(Φ_r y)(dΦ_r v, dΦ_r w)`. -/
theorem inner_flowBoxMetric (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (y : S) (v w : TangentSpace (𝓡 n) y) :
    (flowBoxMetric hI hIn hcompat S r).inner y v w =
      (SliceManifold.metric F r n).inner (flowBoxMap hI hIn hcompat S r hr y)
        (mfderiv (𝓡 n) (𝓡 n) (flowBoxMap hI hIn hcompat S r hr) y v)
        (mfderiv (𝓡 n) (𝓡 n) (flowBoxMap hI hIn hcompat S r hr) y w) := by
  rw [flowBoxMetric_eq hI hIn hcompat S r hr, localPullMetric_inner]

/-- **At the initial time the metric of the flow box is the slice metric**:
`g'_t(y)(v, w) = g_t(y)(v, w)` (`Φ_t` is the inclusion). -/
theorem inner_flowBoxMetric_self (S : Opens (SliceManifold F t n)) (y : S)
    (v w : TangentSpace (𝓡 n) y) :
    (flowBoxMetric hI hIn hcompat S t).inner y v w =
      (SliceManifold.metric F t n).inner (y : SliceManifold F t n) v w := by
  have h : ∀ z ∈ S, t ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (z : F.regularPart) := fun z _ => mem_survivalTimes_self hI hIn hcompat z
  have hΦ : flowBoxMap hI hIn hcompat S t h = Subtype.val :=
    funext (flowBoxMap_self hI hIn hcompat S h)
  rw [inner_flowBoxMetric hI hIn hcompat S t h, hΦ, mfderiv_subtype_val_apply,
    mfderiv_subtype_val_apply]

/-- **At the initial time the metric of the flow box is the restricted slice metric**:
`g'_t = g_t|_S` (DG's `restrictOpen`). -/
theorem flowBoxMetric_self (S : Opens (SliceManifold F t n)) :
    flowBoxMetric hI hIn hcompat S t = (SliceManifold.metric F t n).restrictOpen S :=
  SmoothRiemannianMetric.ext_inner fun y v w => by
    rw [inner_flowBoxMetric_self, SmoothRiemannianMetric.restrictOpen_inner]

/-- **The metric of the flow box in a chart** (lane FB-5b): if `Φ_r = ι_ψ ∘ θ` near `y` and `θ`
is differentiable at `y`, then `g'_r = θ^* g^ψ_r` at `y`. -/
theorem inner_flowBoxMetric_eq_of_eventuallyEq (S : Opens (SliceManifold F t n)) {r : ℝ}
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    {ψ : F.RegularChart} (hrψ : r ∈ ψ.openTimes) (hn : ψ.dim = n) {θ : S → ψ.Carrier} {y : S}
    (hΦ : flowBoxMap hI hIn hcompat S r hr =ᶠ[𝓝 y] ψ.toSliceManifold hrψ hn ∘ θ)
    (hθ : MDifferentiableAt (𝓡 n) (𝓡 ψ.dim) θ y) (v w : TangentSpace (𝓡 n) y) :
    (flowBoxMetric hI hIn hcompat S r).inner y v w =
      (ψ.metric r).inner (θ y) (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y v)
        (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y w) := by
  rw [flowBoxMetric_eq hI hIn hcompat S r hr]
  exact RegularChart.inner_localPullMetric_sliceMetric_of_eventuallyEq ψ hrψ hn _ hΦ hθ v w

/-- **The local chart form of the metric of the flow box** (lane FB-5b): near `y₀ ∈ S`, for a
survival time `r₀` of `y₀`, there are a regular chart `ψ` with `r₀ ∈ ψ.openTimes` and
`dim ψ = n`, an open `V ∋ y₀` and an injective local diffeomorphism `θ : S → M'_ψ` on `V`,
independent of the time, with `g'_r = θ^* g^ψ_r` on `V` for every `r ∈ ψ.openTimes` until which
all of `S` survives. -/
theorem exists_inner_flowBoxMetric_eq_chart (S : Opens (SliceManifold F t n)) (y₀ : S) {r₀ : ℝ}
    (hr₀ : r₀ ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      ((y₀ : SliceManifold F t n) : F.regularPart)) :
    ∃ (ψ : F.RegularChart) (_ : r₀ ∈ ψ.openTimes) (_ : ψ.dim = n) (V : Set S)
      (θ : S → ψ.Carrier),
      IsOpen V ∧ y₀ ∈ V ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 ψ.dim) ∞ θ V ∧ InjOn θ V ∧
      ∀ r ∈ ψ.openTimes,
        (∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
          (y : F.regularPart)) → ∀ y ∈ V, ∀ v w : TangentSpace (𝓡 n) y,
        (flowBoxMetric hI hIn hcompat S r).inner y v w =
          (ψ.metric r).inner (θ y) (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y v)
            (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y w) := by
  obtain ⟨ψ, hr₀ψ, hn, V, θ, hVo, hy₀V, hθ, hθinj, -, hΦ⟩ :=
    exists_flowBoxMap_eq_toSliceManifold hI hIn hcompat y₀ hr₀
  refine ⟨ψ, hr₀ψ, hn, V, θ, hVo, hy₀V, hθ, hθinj, fun r hrψ hr y hy v w => ?_⟩
  refine inner_flowBoxMetric_eq_of_eventuallyEq hI hIn hcompat S hr hrψ hn ?_ ?_ v w
  · filter_upwards [hVo.mem_nhds hy] with z hz using hΦ r hrψ hr z hz
  · exact (hθ ⟨y, hy⟩).contMDiffAt.mdifferentiableAt (by simp)

/-- **The local chart form over a set of times** (the shape consumed by the assembly lane FB-9):
if every point of `S` survives on `J` and `r₀ ∈ J`, then near `y₀` there are a regular chart `ψ`
of dimension `n`, an open `V ∋ y₀` and one injective local diffeomorphism `θ : S → M'_ψ` on `V`
such that `ψ.openTimes ∩ J` is a neighbourhood of `r₀` in `J` and
`g^ψ_r(θ a)(dθ v, dθ w) = g'_r(a)(v, w)` for every `r ∈ ψ.openTimes ∩ J` and `a ∈ V`. The chart
`ψ` is a witness of regularity, not a canonical chart. -/
theorem exists_inner_chart_eq_flowBoxMetric_of_subset (S : Opens (SliceManifold F t n))
    {J : Set ℝ} (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) (y₀ : S) {r₀ : ℝ} (hr₀ : r₀ ∈ J) :
    ∃ (ψ : F.RegularChart) (_ : ψ.dim = n) (V : Set S) (θ : S → ψ.Carrier),
      IsOpen V ∧ y₀ ∈ V ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 ψ.dim) ∞ θ V ∧ InjOn θ V ∧
      ψ.openTimes ∩ J ∈ 𝓝[J] r₀ ∧
      ∀ r ∈ ψ.openTimes ∩ J, ∀ a ∈ V, ∀ v w : TangentSpace (𝓡 n) a,
        (ψ.metric r).inner (θ a) (mfderiv (𝓡 n) (𝓡 ψ.dim) θ a v)
            (mfderiv (𝓡 n) (𝓡 ψ.dim) θ a w) =
          (flowBoxMetric hI hIn hcompat S r).inner a v w := by
  obtain ⟨ψ, hr₀ψ, hn, V, θ, hVo, hy₀V, hθ, hθinj, hinner⟩ :=
    exists_inner_flowBoxMetric_eq_chart hI hIn hcompat S y₀ (hsurv _ y₀.2 hr₀)
  have hJI : J ⊆ I :=
    (hsurv _ y₀.2).trans ((F.regularPartSpacetime hI hIn hcompat).survivalTimes_subset _)
  exact ⟨ψ, hn, V, θ, hVo, hy₀V, hθ, hθinj,
    inter_mem (nhdsWithin_mono _ hJI (ψ.openTimes_mem_nhdsWithin r₀ hr₀ψ)) self_mem_nhdsWithin,
    fun r hr a ha v w => (hinner r hr.1 (fun z hz => hsurv z hz hr.2) a ha v w).symm⟩

/-- **Ricci naturality along the flow-box map**:
`Ric(g'_r)(y)(v, w) = Ric(g_r)(Φ_r y)(dΦ_r v, dΦ_r w)` (DG's `ricciTensor_localPull`). -/
theorem ricciTensor_flowBoxMetric (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (y : S) (v w : TangentSpace (𝓡 n) y) :
    ricciTensor (flowBoxMetric hI hIn hcompat S r) y v w =
      ricciTensor (SliceManifold.metric F r n) (flowBoxMap hI hIn hcompat S r hr y)
        (mfderiv (𝓡 n) (𝓡 n) (flowBoxMap hI hIn hcompat S r hr) y v)
        (mfderiv (𝓡 n) (𝓡 n) (flowBoxMap hI hIn hcompat S r hr) y w) := by
  rw [flowBoxMetric_eq hI hIn hcompat S r hr]
  exact ricciTensor_localPull _ _ _ y v w

/-- **The Ricci tensor of the metric of the flow box in a chart**: if `Φ_r = ι_ψ ∘ θ` near `y`
and `θ` is differentiable at `y`, then `Ric(g'_r)(y)(v, w) = Ric(g^ψ_r)(θ y)(dθ v, dθ w)`. -/
theorem ricciTensor_flowBoxMetric_eq_of_eventuallyEq (S : Opens (SliceManifold F t n)) {r : ℝ}
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    {ψ : F.RegularChart} (hrψ : r ∈ ψ.openTimes) (hn : ψ.dim = n) {θ : S → ψ.Carrier} {y : S}
    (hΦ : flowBoxMap hI hIn hcompat S r hr =ᶠ[𝓝 y] ψ.toSliceManifold hrψ hn ∘ θ)
    (hθ : MDifferentiableAt (𝓡 n) (𝓡 ψ.dim) θ y) (v w : TangentSpace (𝓡 n) y) :
    ricciTensor (flowBoxMetric hI hIn hcompat S r) y v w =
      ricciTensor (ψ.metric r) (θ y) (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y v)
        (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y w) := by
  rw [ricciTensor_flowBoxMetric hI hIn hcompat S r hr]
  exact RegularChart.ricciTensor_sliceMetric_mfderiv_of_eventuallyEq ψ hrψ hn hΦ hθ v w

/-- **The Ricci flow equation for the metric of the flow box** (lane FB-5b): if every point of
`S` survives until every time of `J`, then at every `s ∈ J`,
`∂_r g'_r(y)(v, w) = -2 Ric(g'_s)(y)(v, w)` with the derivative taken within `J`. -/
theorem hasDerivWithinAt_inner_flowBoxMetric (S : Opens (SliceManifold F t n)) {J : Set ℝ}
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) {s : ℝ} (hs : s ∈ J) (y : S) (v w : TangentSpace (𝓡 n) y) :
    HasDerivWithinAt (fun r => (flowBoxMetric hI hIn hcompat S r).inner y v w)
      (-2 * ricciTensor (flowBoxMetric hI hIn hcompat S s) y v w) J s := by
  set 𝓢 := F.regularPartSpacetime hI hIn hcompat with h𝓢
  have hrS : ∀ r ∈ J, ∀ z ∈ S, r ∈ 𝓢.survivalTimes (z : F.regularPart) :=
    fun r hr z hz => hsurv z hz hr
  obtain ⟨ψ, hsψ, hn, V, θ, hVo, hyV, hθ, -, -, hΦ⟩ :=
    exists_flowBoxMap_eq_toSliceManifold hI hIn hcompat y (hsurv _ y.2 hs)
  have hθy : MDifferentiableAt (𝓡 n) (𝓡 ψ.dim) θ y :=
    (hθ ⟨y, hyV⟩).contMDiffAt.mdifferentiableAt (by simp)
  have hev : ∀ r (hrψ : r ∈ ψ.openTimes) (hr : ∀ z ∈ S, r ∈ 𝓢.survivalTimes (z : F.regularPart)),
      flowBoxMap hI hIn hcompat S r hr =ᶠ[𝓝 y] ψ.toSliceManifold hrψ hn ∘ θ :=
    fun r hrψ hr => by filter_upwards [hVo.mem_nhds hyV] with z hz using hΦ r hrψ hr z hz
  have hJI : J ⊆ I := (hsurv _ y.2).trans (𝓢.survivalTimes_subset _)
  have hψJ : ψ.openTimes ∈ 𝓝[J] s := nhdsWithin_mono _ hJI (ψ.openTimes_mem_nhdsWithin s hsψ)
  have heq := ψ.isRicciFlowOn.equation s (ψ.openTimes_subset hsψ) (θ y)
    (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y v) (mfderiv (𝓡 n) (𝓡 ψ.dim) θ y w)
  rw [ricciTensor_flowBoxMetric_eq_of_eventuallyEq hI hIn hcompat S (hrS s hs) hsψ hn
    (hev s hsψ (hrS s hs)) hθy]
  refine (heq.mono_of_mem_nhdsWithin
    (mem_of_superset hψJ ψ.openTimes_subset)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hψJ, self_mem_nhdsWithin] with r hrψ hrJ
    exact inner_flowBoxMetric_eq_of_eventuallyEq hI hIn hcompat S (hrS r hrJ) hrψ hn
      (hev r hrψ (hrS r hrJ)) hθy v w
  · exact inner_flowBoxMetric_eq_of_eventuallyEq hI hIn hcompat S (hrS s hs) hsψ hn
      (hev s hsψ (hrS s hs)) hθy v w

/-- **Joint smoothness of the metric of the flow box within a slab, in chart Gram
coefficients**: if every point of `S` survives on `[c, d]`, each chart Gram coefficient
`(r, y) ↦ g'_r(y)(e_i(y), e_j(y))` is smooth within `[c, d] × U_{x₀}`. Near `(s, y)` it is the
chart Gram coefficient of `θ^* g^ψ_r` for the local form at `(y, s)`, with `g^ψ` jointly smooth
on a sub-slab `[c', d'] ⊆ ψ.times` that is a neighbourhood of `s` in `[c, d]`. -/
theorem chartGramMatrix_flowBoxMetric_contMDiffOn (S : Opens (SliceManifold F t n)) {c d : ℝ}
    (hsurv : ∀ y ∈ S, Icc c d ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) (x₀ : S) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun p : ℝ × S => chartGramMatrix (flowBoxMetric hI hIn hcompat S p.1) x₀ p.2 i j)
      (Icc c d ×ˢ
        (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀).baseSet) := by
  rintro ⟨s, y⟩ ⟨hs, hy⟩
  set 𝓢 := F.regularPartSpacetime hI hIn hcompat with h𝓢
  have hrS : ∀ r ∈ Icc c d, ∀ z ∈ S, r ∈ 𝓢.survivalTimes (z : F.regularPart) :=
    fun r hr z hz => hsurv z hz hr
  obtain ⟨ψ, hsψ, hn, V, θ, hVo, hyV, hθ, -, -, hΦ⟩ :=
    exists_flowBoxMap_eq_toSliceManifold hI hIn hcompat y (hsurv _ y.2 hs)
  have hJI : Icc c d ⊆ I := (hsurv _ y.2).trans (𝓢.survivalTimes_subset _)
  have hψJ : ψ.openTimes ∈ 𝓝[Icc c d] s :=
    nhdsWithin_mono _ hJI (ψ.openTimes_mem_nhdsWithin s hsψ)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hψJ
  have hmem : ∀ r ∈ Icc c d, |r - s| < ε → r ∈ ψ.times := fun r hr hrs =>
    ψ.openTimes_subset (hεsub ⟨by rwa [mem_ball, Real.dist_eq], hr⟩)
  set c' := max c (s - ε / 2) with hc'
  set d' := min d (s + ε / 2) with hd'
  have hc'cd : c' ∈ Icc c d := ⟨le_max_left _ _, max_le (hs.1.trans hs.2) (by linarith [hs.2])⟩
  have hd'cd : d' ∈ Icc c d := ⟨le_min (hs.1.trans hs.2) (by linarith [hs.1]), min_le_left _ _⟩
  have hc'ψ : c' ∈ ψ.times := hmem c' hc'cd (by
    rw [abs_lt]; constructor <;> [linarith [le_max_right c (s - ε / 2)]; linarith [max_le hs.1
      (show s - ε / 2 ≤ s by linarith)]])
  have hd'ψ : d' ∈ ψ.times := hmem d' hd'cd (by
    rw [abs_lt]; constructor <;> [linarith [le_min hs.2 (show s ≤ s + ε / 2 by linarith)];
      linarith [min_le_right d (s + ε / 2)]])
  have hc'd' : c' ≤ d' := max_le (le_min (hs.1.trans hs.2) (by linarith [hs.1]))
    (le_min (by linarith [hs.2]) (by linarith))
  have hg := (ψ.isRicciFlowOn.locallySmooth c' hc'ψ d' hd'ψ hc'd').contMDiffOn
  refine chartGramMatrix_contMDiffWithinAt_of_eventually_pullback_inner ψ.metric (Icc c' d') hg
    (flowBoxMetric hI hIn hcompat S) (Icc c d) (f := θ) (hθ ⟨y, hyV⟩).contMDiffAt hs ?_ ?_ x₀ i j
    hy
  · filter_upwards [inter_mem_nhdsWithin (Icc c d)
      (Ioo_mem_nhds (show s - ε / 2 < s by linarith) (show s < s + ε / 2 by linarith)),
      self_mem_nhdsWithin] with r hr hrcd
    exact ⟨max_le hrcd.1 hr.2.1.le, le_min hrcd.2 hr.2.2.le⟩
  · have hfst : ∀ᶠ q in 𝓝[Icc c d ×ˢ univ] (s, y), q.1 ∈ ψ.openTimes ∩ Icc c d :=
      (continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun q hq => hq.1).eventually
        (inter_mem hψJ self_mem_nhdsWithin)
    have hsnd : ∀ᶠ q in 𝓝[Icc c d ×ˢ univ] (s, y), q.2 ∈ V :=
      nhdsWithin_le_nhds ((continuous_snd.tendsto (s, y)).eventually (hVo.mem_nhds hyV))
    filter_upwards [hfst, hsnd] with q hq hqV
    intro v w
    refine inner_flowBoxMetric_eq_of_eventuallyEq hI hIn hcompat S (hrS q.1 hq.2) hq.1 hn ?_
      ((hθ ⟨q.2, hqV⟩).contMDiffAt.mdifferentiableAt (by simp)) v w
    filter_upwards [hVo.mem_nhds hqV] with z hz using hΦ q.1 hq.1 (hrS q.1 hq.2) z hz

/-- **Local smooth extendibility of the metric of the flow box** (lane FB-5b): if every point of
`S` survives on `[c, d]`, the family `r ↦ g'_r` is locally smoothly extendible across
`[c, d] × S` (`MetricFamilyLocallySmoothOn`). -/
theorem metricFamilyLocallySmoothOn_flowBoxMetric (S : Opens (SliceManifold F t n)) {c d : ℝ}
    (hcd : c ≤ d)
    (hsurv : ∀ y ∈ S, Icc c d ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) :
    MetricFamilyLocallySmoothOn (flowBoxMetric hI hIn hcompat S) c d :=
  metricFamilyLocallySmoothOn_of_chartGramMatrix _ hcd fun x₀ i j =>
    chartGramMatrix_flowBoxMetric_contMDiffOn hI hIn hcompat S hsurv x₀ i j

/-- **The pulled-back Ricci flow** (lane FB-5b): if every point of the open set `S` of the slice
manifold survives until every time of `J`, then `r ↦ g'_r = Φ_r^* g_r` is a smooth Ricci flow on
`J`. No openness, connectedness or containment in `I` is asked of `J` (each `I'_y` is an interval
inside `I`). These are the `metric` and `isRicciFlowOn` fields of the regular chart with carrier
`S` and time interval `J` (FB-9). -/
theorem isRicciFlowOn_flowBoxMetric (S : Opens (SliceManifold F t n)) {J : Set ℝ}
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) :
    IsRicciFlowOn (flowBoxMetric hI hIn hcompat S) J where
  locallySmooth _ hc _ hd hcd :=
    metricFamilyLocallySmoothOn_flowBoxMetric hI hIn hcompat S hcd fun y hy =>
      ((F.regularPartSpacetime hI hIn hcompat).ordConnected_survivalTimes _).out
        (hsurv y hy hc) (hsurv y hy hd)
  equation _ hs y v w := hasDerivWithinAt_inner_flowBoxMetric hI hIn hcompat S hsurv hs y v w

end SliceManifold

end Bamler.MetricFlow

end
