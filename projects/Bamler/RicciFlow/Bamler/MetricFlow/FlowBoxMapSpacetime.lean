/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxMap
import RicciFlow.Bamler.MetricFlow.SliceMetricDistance

/-!
# The flow box in space-time: condition (2) of a regular chart

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11 (condition (2)), Theorem 9.12(a). Lane FB-4 of the flow-box plan (scout
S-FLOWBOX) toward the named hypothesis `UnscathedChartRealizationK`
(`Bamler.MetricFlow.ChartRealization`).

For an open set `S` of the slice manifold `SliceManifold F t n` and a set of times `J`, relatively
open in `I`, until which every point of `S` survives, the flow box `(y, r) ↦ y(r)` is an open
embedding of `S × J` into the regular part, hence into space-time. Composed with the slice cast
`toSlice` of IC-53, this is condition (2) of a regular chart with carrier `S`, time interval `J`
and slice maps `flowBoxSlice`, in the exact shape of the structure field
`RegularChart.isOpenEmbedding`.

## Main definitions

- `SliceManifold.flowBoxSlice hI hIn hcompat S r hrI hr`: the slice map `S → X_r`,
  `y ↦ toSlice (Φ_r y)`, the flow-box map followed by the slice cast.

## Main results

- `SliceManifold.mk_flowBoxSlice`: `(r, flowBoxSlice … y) = y(r)` in space-time (`mk_toSlice`).
- `SliceManifold.isOpenEmbedding_survivalPoint_prod`: `(y, r) ↦ y(r)` is an open embedding
  `S × J → R`, for `J` relatively open in `I` (`∀ r ∈ J, J ∈ 𝓝[I] r`) with `J ⊆ I'_y` for every
  `y ∈ S`. Neither `t ∈ J` nor connectedness of `J` is needed.
- `SliceManifold.isOpenEmbedding_flowBoxSlice`: condition (2),
  `IsOpenEmbedding fun p : S × J => (⟨⟨p.2, _⟩, flowBoxSlice … p.2 _ _ p.1⟩ : F.SpaceTime)`.

## Proof of openness

Near `(y₀, r₀)`, the local form `exists_flowBoxMap_eq_toSliceManifold` writes
`y(r) = ψ(θ y, r)` for `y` in an open `V ∋ y₀` and every `r ∈ ψ.openTimes`, with `θ` a local
homeomorphism on `V`. A product neighbourhood `U × T` of `(y₀, r₀)` is sent onto the image under
the open embedding `ψ` of `θ(U ∩ V) × T'`, where `T'` is `T` read in `ψ.openTimes`; `θ(U ∩ V)` is
a neighbourhood of `θ y₀`, and `T'` is a neighbourhood of `r₀` because `T` is a neighbourhood of
`r₀` in `J`, `J` one in `I`, and `ψ.openTimes ⊆ I`.
-/

open Set Filter Topology TopologicalSpace
open RicciFlow.Geometry
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

namespace SliceManifold

variable (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **The slice maps of the flow box** (lane FB-4): for `r ∈ I` until which every point of the
open set `S` survives, `y ↦ toSlice (Φ_r y) ∈ X_r`, the flow-box map followed by the slice cast
of IC-53. These are the slice maps `φ_r` of the regular chart with carrier `S`. -/
def flowBoxSlice (S : Opens (SliceManifold F t n)) (r : ℝ) (hrI : r ∈ I)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (y : S) : F.Slice ⟨r, hrI⟩ :=
  toSlice hrI (flowBoxMap hI hIn hcompat S r hr y)

/-- **The flow-box slice point in space-time** is the position at time `r`:
`(r, flowBoxSlice … y) = y(r)`. -/
theorem mk_flowBoxSlice (S : Opens (SliceManifold F t n)) (r : ℝ) (hrI : r ∈ I)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (y : S) :
    (⟨⟨r, hrI⟩, flowBoxSlice hI hIn hcompat S r hrI hr y⟩ : F.SpaceTime) =
      (((F.regularPartSpacetime hI hIn hcompat).survivalPoint
        ((y : SliceManifold F t n) : F.regularPart) r : F.regularPart) : F.SpaceTime) :=
  mk_toSlice hrI _

/-- **The flow box is an open embedding into the regular part** (lane FB-4): if `J` is relatively
open in `I` and every point of the open set `S` survives until every time of `J`, then
`(y, r) ↦ y(r)` is an open embedding `S × J → R`. -/
theorem isOpenEmbedding_survivalPoint_prod (S : Opens (SliceManifold F t n)) {J : Set ℝ}
    (hJ : ∀ r ∈ J, J ∈ 𝓝[I] r)
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) :
    IsOpenEmbedding fun p : S × J =>
      (F.regularPartSpacetime hI hIn hcompat).survivalPoint
        ((p.1 : SliceManifold F t n) : F.regularPart) p.2 := by
  set 𝓢 := F.regularPartSpacetime hI hIn hcompat with h𝓢
  set f : S × J → F.regularPart := fun p =>
    𝓢.survivalPoint ((p.1 : SliceManifold F t n) : F.regularPart) p.2 with hf
  have hcont : Continuous f := by
    refine (𝓢.continuousOn_survivalPoint_prod t).comp_continuous
      (f := fun p : S × J => (((p.1 : SliceManifold F t n) : F.regularPart), (p.2 : ℝ)))
      (by fun_prop) ?_
    rintro ⟨y, r⟩
    exact ⟨(y : SliceManifold F t n).time_val, hsurv _ y.2 r.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨y, r⟩ ⟨y', r'⟩ h
    have hr : (r : ℝ) = r' :=
      (𝓢.time_survivalPoint (hsurv _ y.2 r.2)).symm.trans
        ((congrArg 𝓢.time h).trans (𝓢.time_survivalPoint (hsurv _ y'.2 r'.2)))
    have hr' : r = r' := Subtype.ext hr
    subst hr'
    have hyy : ((y : SliceManifold F t n) : F.regularPart) = (y' : SliceManifold F t n) :=
      RicciFlowSpacetime.eq_of_survivalPoint_eq
        ((y : SliceManifold F t n).time_val.trans (y' : SliceManifold F t n).time_val.symm)
        (hsurv _ y.2 r.2) (hsurv _ y'.2 r.2) h
    exact Prod.ext (Subtype.ext (ext hyy)) rfl
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj ?_
  refine isOpenMap_iff_nhds_le.2 ?_
  rintro ⟨y₀, r₀⟩
  obtain ⟨ψ, hr₀ψ, -, V, θ, hVo, hy₀V, hθ, -, hrep, -⟩ :=
    exists_flowBoxMap_eq_toSliceManifold hI hIn hcompat y₀ (hsurv _ y₀.2 r₀.2)
  refine Filter.le_map fun N hN => ?_
  obtain ⟨U, hU, T, hT, hUT⟩ := mem_nhds_prod_iff.1 hN
  have hA : θ '' (U ∩ V) ∈ 𝓝 (θ y₀) := by
    rw [← hθ.isLocalHomeomorphOn.map_nhds_eq hy₀V]
    exact image_mem_map (inter_mem hU (hVo.mem_nhds hy₀V))
  have hTI : ((↑) : J → ℝ) '' T ∈ 𝓝[ψ.openTimes] (r₀ : ℝ) := by
    have h1 : ((↑) : J → ℝ) '' T ∈ 𝓝[J] (r₀ : ℝ) := mem_nhds_subtype_iff_nhdsWithin.1 hT
    have h2 : ((↑) : J → ℝ) '' T ∈ 𝓝[I] (r₀ : ℝ) := nhdsWithin_le_of_mem (hJ _ r₀.2) h1
    exact nhdsWithin_mono _ ψ.toRegularPartChart.times_subset h2
  have hB : ((↑) : ψ.openTimes → ℝ) ⁻¹' (((↑) : J → ℝ) '' T) ∈ 𝓝 (⟨r₀, hr₀ψ⟩ : ψ.openTimes) :=
    preimage_coe_mem_nhds_subtype.2 hTI
  have hG : (ψ.toRegularPartChart : ψ.Carrier × ψ.openTimes → F.regularPart) ''
      ((θ '' (U ∩ V)) ×ˢ (((↑) : ψ.openTimes → ℝ) ⁻¹' (((↑) : J → ℝ) '' T))) ∈
        𝓝 (ψ.toRegularPartChart (θ y₀, ⟨r₀, hr₀ψ⟩)) := by
    rw [← ψ.toRegularPartChart.isOpenEmbedding.map_nhds_eq]
    exact image_mem_map (prod_mem_nhds hA hB)
  have hf₀ : f (y₀, r₀) = ψ.toRegularPartChart (θ y₀, ⟨r₀, hr₀ψ⟩) :=
    (hrep y₀ hy₀V r₀ hr₀ψ).2
  rw [hf₀]
  refine mem_of_superset hG ?_
  rintro _ ⟨⟨_, s⟩, ⟨⟨y, ⟨hyU, hyV⟩, rfl⟩, ⟨r, hrT, hrs⟩⟩, rfl⟩
  refine ⟨(y, r), hUT ⟨hyU, hrT⟩, ?_⟩
  change 𝓢.survivalPoint ((y : SliceManifold F t n) : F.regularPart) r = _
  rw [hrs]
  exact (hrep y hyV s s.2).2

/-- **Condition (2) for the flow box** (lane FB-4): if `J ⊆ I` is relatively open in `I` and
every point of the open set `S` survives until every time of `J`, then
`(y, r) ↦ (r, flowBoxSlice … r y)` is an open embedding `S × J → 𝒳`, in the exact shape of the
field `RegularChart.isOpenEmbedding` with `Carrier := S`, `times := J` and
`slice := fun r => flowBoxSlice hI hIn hcompat S r (hJI r.2) _`. -/
theorem isOpenEmbedding_flowBoxSlice (S : Opens (SliceManifold F t n)) {J : Set ℝ}
    (hJI : J ⊆ I) (hJ : ∀ r ∈ J, J ∈ 𝓝[I] r)
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) :
    IsOpenEmbedding fun p : S × J =>
      (⟨⟨p.2, hJI p.2.2⟩, flowBoxSlice hI hIn hcompat S p.2 (hJI p.2.2)
        (fun y hy => hsurv y hy p.2.2) p.1⟩ : F.SpaceTime) := by
  have h := F.isOpen_regularPart.isOpenEmbedding_subtypeVal.comp
    (isOpenEmbedding_survivalPoint_prod hI hIn hcompat S hJ hsurv)
  have heq : (fun p : S × J =>
      (⟨⟨p.2, hJI p.2.2⟩, flowBoxSlice hI hIn hcompat S p.2 (hJI p.2.2)
        (fun y hy => hsurv y hy p.2.2) p.1⟩ : F.SpaceTime)) =
      Subtype.val ∘ fun p : S × J =>
        (F.regularPartSpacetime hI hIn hcompat).survivalPoint
          ((p.1 : SliceManifold F t n) : F.regularPart) p.2 :=
    funext fun p => mk_flowBoxSlice hI hIn hcompat S p.2 (hJI p.2.2) _ p.1
  rw [heq]
  exact h

end SliceManifold

end Bamler.MetricFlow

end
