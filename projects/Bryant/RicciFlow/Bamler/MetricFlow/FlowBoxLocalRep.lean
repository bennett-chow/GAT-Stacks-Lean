/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxMapSpacetime

/-!
# Local representations of a flow-box pre-chart

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11 and the proof of Theorem 9.12 ("any inclusion map of a product domain on `R`
satisfies the properties of Definition 9.11"). Interface of lanes FB-7 and FB-8 of the flow-box
plan (scout S-FLOWBOX) toward the named hypothesis `UnscathedChartRealizationK`
(`Bamler.MetricFlow.ChartRealization`).

A **pre-chart** is the data `(M', T, g', σ)` of a regular chart without conditions (2)–(5): a
manifold `M'`, a set of times `T ⊆ I`, metrics `g'_r` on `M'` and slice maps `σ_r : M' → X_r`.
Conditions (4) and (5) are proved for a pre-chart (lanes FB-7 and FB-8) from one local hypothesis:
near every point `y₀` and time `r₀ ∈ T`, the pre-chart is a regular chart `ψ` read through a
**time-independent** isometric local diffeomorphism `θ : M' → M'_ψ`.

## Main definitions

- `IsFlowBoxLocalRep hTI g' σ ψ θ U J₀`: on the open set `U ⊆ M'` and at the times `r ∈ T ∩ J₀`,
  `J₀ ⊆ openTimes ψ`, the pre-chart is `ψ` read through `θ`: `θ` is a `C^∞` local diffeomorphism on
  `U`, `(r, σ_r y) = ψ(θ y, r)` in space-time for `y ∈ U`, and `θ^* g^ψ_r = g'_r` on `U` for
  `r ∈ J₀`.
- `FlowBoxLocalRep hTI g' σ y₀ r₀`: some `(ψ, θ, U, J₀)` with `y₀ ∈ U` and `J₀ ∈ 𝓝[T] r₀` is a
  local representation. The lanes FB-7 and FB-8 take `∀ r ∈ T, ∀ y, FlowBoxLocalRep hTI g' σ y r`
  as an ordinary hypothesis.

## Main results

- `IsFlowBoxLocalRep.slice_eq`: on the representation, `σ_r y = ψ_r (θ y)`.
- `RegularChart.flowBoxLocalRep_self`: **non-vacuity**. Every regular chart, restricted to its
  relatively open times, is represented by itself through `θ = id`.
- `SliceManifold.isFlowBoxLocalRep_flowBoxSlice`: **the slice half for the flow box** (from IC-54).
  For an open set `S` of the slice manifold and times `T ⊆ I` until which all of `S` survives, the
  pre-chart with slice maps `flowBoxSlice` has, near every `(y₀, r₀)`, a chart `ψ` and a map `θ`,
  an injective local diffeomorphism on an open `U ∋ y₀`, with `Φ_r = ι_ψ ∘ θ` on `U`, such that
  `(ψ, θ, U, T ∩ openTimes ψ)` is a local representation of `(S, T, g', flowBoxSlice)` for every
  metric family `g'` with `θ^* g^ψ_r = g'_r` on `U` at the times of `T ∩ openTimes ψ`. Only that
  metric clause is left to the metric lane.

## Design

The slice equation is stated in space-time, which avoids casts between `F.Slice ⟨r, h⟩` for
different proofs `h`. Neither `r₀ ∈ openTimes ψ` nor `dim ψ = n` is part of the definition: the
first follows from `J₀ ∈ 𝓝[T] r₀` and `J₀ ⊆ openTimes ψ`, and neither is used by the lanes.
-/

open Set Filter Topology TopologicalSpace
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

section Contract

variable {n : ℕ} {M' : Type u} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M'] {T : Set ℝ}

/-- **A local representation of a pre-chart by a regular chart.** On the open set `U ⊆ M'` and
at the times `r ∈ T ∩ J₀`, with `J₀ ⊆ openTimes ψ`, the pre-chart `(M', T, g', σ)` is the regular
chart `ψ` read through the time-independent map `θ : M' → M'_ψ`: `θ` is a `C^∞` local
diffeomorphism on `U`, `(r, σ_r y) = ψ(θ y, r)` in space-time for `y ∈ U`, and
`θ^* g^ψ_r = g'_r` on `U`. -/
structure IsFlowBoxLocalRep (hTI : T ⊆ I) (g' : ℝ → SmoothRiemannianMetric (𝓡 n) M')
    (σ : ∀ r : T, M' → F.Slice ⟨r, hTI r.2⟩) (ψ : F.RegularChart) (θ : M' → ψ.Carrier)
    (U : Set M') (J₀ : Set ℝ) : Prop where
  /-- The representing set is open. -/
  isOpen : IsOpen U
  /-- The representing times are relatively open times of `ψ`. -/
  subset_openTimes : J₀ ⊆ ψ.openTimes
  /-- `θ` is a `C^∞` local diffeomorphism on `U`. -/
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn (𝓡 n) (𝓡 ψ.dim) ∞ θ U
  /-- The slices agree in space-time: `(r, σ_r y) = ψ(θ y, r)`. -/
  mk_slice_eq : ∀ (r : ℝ) (hrT : r ∈ T) (hrψ : r ∈ ψ.times), r ∈ J₀ → ∀ y ∈ U,
    (⟨⟨r, hTI hrT⟩, σ ⟨r, hrT⟩ y⟩ : F.SpaceTime) = ψ.toSpaceTime (θ y, ⟨r, hrψ⟩)
  /-- The metrics agree: `θ^* g^ψ_r = g'_r` on `U`, for every `r ∈ J₀` (only the times of
  `T ∩ J₀` are used by FB-7/FB-8; asking all of `J₀` is harmless because `J₀` can always be
  intersected with `T`, as `flowBoxLocalRep_flowBoxMetric` does with `J₀ = T ∩ openTimes ψ`). -/
  inner_eq : ∀ r ∈ J₀, ∀ a ∈ U, ∀ v w : TangentSpace (𝓡 n) a,
    (ψ.metric r).inner (θ a) (mfderiv (𝓡 n) (𝓡 ψ.dim) θ a v)
        (mfderiv (𝓡 n) (𝓡 ψ.dim) θ a w) =
      (g' r).inner a v w

/-- **A pre-chart is locally a regular chart near `(y₀, r₀)`**: some regular chart `ψ`, map
`θ : M' → M'_ψ`, open `U ∋ y₀` and time neighbourhood `J₀ ∈ 𝓝[T] r₀` form a local representation
(`IsFlowBoxLocalRep`). -/
def FlowBoxLocalRep (hTI : T ⊆ I) (g' : ℝ → SmoothRiemannianMetric (𝓡 n) M')
    (σ : ∀ r : T, M' → F.Slice ⟨r, hTI r.2⟩) (y₀ : M') (r₀ : ℝ) : Prop :=
  ∃ (ψ : F.RegularChart) (θ : M' → ψ.Carrier) (U : Set M') (J₀ : Set ℝ),
    y₀ ∈ U ∧ J₀ ∈ 𝓝[T] r₀ ∧ IsFlowBoxLocalRep hTI g' σ ψ θ U J₀

variable {hTI : T ⊆ I} {g' : ℝ → SmoothRiemannianMetric (𝓡 n) M'}
  {σ : ∀ r : T, M' → F.Slice ⟨r, hTI r.2⟩} {ψ : F.RegularChart} {θ : M' → ψ.Carrier}
  {U : Set M'} {J₀ : Set ℝ}

/-- **On a local representation the slices are those of the chart**: `σ_r y = ψ_r (θ y)`. -/
theorem IsFlowBoxLocalRep.slice_eq (h : IsFlowBoxLocalRep hTI g' σ ψ θ U J₀) {r : ℝ}
    (hrT : r ∈ T) (hrψ : r ∈ ψ.times) (hrJ : r ∈ J₀) {y : M'} (hy : y ∈ U) :
    σ ⟨r, hrT⟩ y = ψ.slice ⟨r, hrψ⟩ (θ y) :=
  (ψ.eq_slice_of_toSpaceTime_eq (t := ⟨r, hrψ⟩) (y := σ ⟨r, hrT⟩ y)
    (h.mk_slice_eq r hrT hrψ hrJ y hy).symm).2.symm

end Contract

/-- **Every regular chart is represented by itself** (non-vacuity of `FlowBoxLocalRep`): the
chart `φ`, restricted to its relatively open times, is a local representation of itself through
`θ = id` on `U = univ` at the times `J₀ = openTimes φ`. -/
theorem RegularChart.flowBoxLocalRep_self (φ : F.RegularChart) (y : φ.Carrier) (r : ℝ) :
    FlowBoxLocalRep (φ.openTimes_subset.trans φ.times_subset) φ.metric
      (fun s => φ.slice ⟨s, φ.openTimes_subset s.2⟩) y r := by
  refine ⟨φ, id, univ, φ.openTimes, mem_univ y, self_mem_nhdsWithin, ⟨isOpen_univ, subset_rfl,
    (Diffeomorph.refl (𝓡 φ.dim) φ.Carrier ∞).isLocalDiffeomorph.isLocalDiffeomorphOn univ,
    fun s hsT hsφ _ a _ => rfl, fun s _ a _ v w => ?_⟩⟩
  simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq]

namespace SliceManifold

variable {t : ℝ} {n : ℕ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **The slice half of the local representation of a flow box** (from IC-54). Let `S` be an open
set of the slice manifold at time `t`, and `T ⊆ I` a set of times until which every point of `S`
survives. Near every `y₀ ∈ S` and `r₀ ∈ T` there are a regular chart `ψ` with `dim ψ = n`, an open
`U ∋ y₀` and a map `θ : S → M'_ψ`, an injective local diffeomorphism on `U` and independent of time
(both exposed, so that the metric clause can be proved pointwise on `U`), with `Φ_r = ι_ψ ∘ θ` on
`U` for every `r ∈ T ∩ openTimes ψ`, such that `(ψ, θ, U, T ∩ openTimes ψ)` is a local
representation of the pre-chart `(S, T, g', flowBoxSlice)` for every metric family `g'` with `θ^*
g^ψ_r = g'_r` on `U` at the times of `T ∩ openTimes ψ`, and `T ∩ openTimes ψ ∈ 𝓝[T] r₀`. -/
theorem isFlowBoxLocalRep_flowBoxSlice (S : Opens (SliceManifold F t n)) {T : Set ℝ}
    (hTI : T ⊆ I)
    (hsurv : ∀ y ∈ S, T ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart))
    (y₀ : S) {r₀ : ℝ} (hr₀ : r₀ ∈ T) :
    ∃ (ψ : F.RegularChart) (hn : ψ.dim = n) (θ : S → ψ.Carrier) (U : Set S),
      IsOpen U ∧ y₀ ∈ U ∧ T ∩ ψ.openTimes ∈ 𝓝[T] r₀ ∧
      IsLocalDiffeomorphOn (𝓡 n) (𝓡 ψ.dim) ∞ θ U ∧ InjOn θ U ∧
      (∀ (r : ℝ) (hrT : r ∈ T) (hrψ : r ∈ ψ.openTimes), ∀ y ∈ U,
        flowBoxMap hI hIn hcompat S r (fun z hz => hsurv z hz hrT) y =
          ψ.toSliceManifold hrψ hn (θ y)) ∧
      ∀ g' : ℝ → SmoothRiemannianMetric (𝓡 n) S,
        (∀ r ∈ T ∩ ψ.openTimes, ∀ a ∈ U, ∀ v w : TangentSpace (𝓡 n) a,
          (ψ.metric r).inner (θ a) (mfderiv (𝓡 n) (𝓡 ψ.dim) θ a v)
              (mfderiv (𝓡 n) (𝓡 ψ.dim) θ a w) =
            (g' r).inner a v w) →
        IsFlowBoxLocalRep hTI g'
          (fun r => flowBoxSlice hI hIn hcompat S r (hTI r.2) fun z hz => hsurv z hz r.2)
          ψ θ U (T ∩ ψ.openTimes) := by
  obtain ⟨ψ, hr₀ψ, hn, U, θ, hUo, hy₀U, hθ, hθinj, hrep, hΦ⟩ :=
    exists_flowBoxMap_eq_toSliceManifold hI hIn hcompat y₀ (hsurv _ y₀.2 hr₀)
  refine ⟨ψ, hn, θ, U, hUo, hy₀U,
    inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ hTI (ψ.openTimes_mem_nhdsWithin r₀ hr₀ψ)),
    hθ, hθinj, fun r hrT hrψ y hy => hΦ r hrψ _ y hy, fun g' hinner => ⟨hUo, inter_subset_right,
      hθ, fun r hrT hrψ hrJ y hy => ?_, hinner⟩⟩
  rw [mk_flowBoxSlice]
  exact congrArg Subtype.val (hrep y hy r hrJ.2).2

end SliceManifold

end Bamler.MetricFlow

end
