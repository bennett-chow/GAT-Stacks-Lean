/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SliceManifoldBridge
import RicciFlow.Bamler.Spacetime.FlowBox
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-!
# The flow-box map on the slice manifold

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definitions 9.3 and 9.11, Theorem 9.12(a). Lane FB-4 of the flow-box plan (scout S-FLOWBOX)
toward the named hypothesis `UnscathedChartRealizationK` (`Bamler.MetricFlow.ChartRealization`).

Let `𝓢 = F.regularPartSpacetime hI hIn hcompat` be the regular part of a metric flow as a Ricci
flow spacetime, `S` an open set of the slice manifold `SliceManifold F t n` (IC-50), and `r` a time
until which every point of `S` survives. The **flow-box map** `Φ_r : S → SliceManifold F r n`,
`y ↦ y(r)`, sends a point to its position at time `r` along the integral curve of `∂_𝔱`.

## Main definitions

- `SliceManifold.flowBoxMap hI hIn hcompat S r hr`: the map `Φ_r`, for
  `hr : ∀ y ∈ S, r ∈ I'_y`. Its value is `𝓢.survivalPoint y r` (`coe_flowBoxMap`, by `rfl`); it
  does not depend on an interval of times, only on survival until `r`.

## Main results

- `SliceManifold.survivalPoint_mem`, `SliceManifold.exists_survivalPoint_eq`: the position at time
  `r` of a point of `SliceManifold F t n` is a point of `SliceManifold F r n` (the same `n`).
- `SliceManifold.flowBoxMap_self`: `Φ_t` is the inclusion of `S`.
- `SliceManifold.injective_flowBoxMap`: `Φ_r` is injective (worldlines of distinct points of one
  slice do not meet).
- `SliceManifold.exists_flowBoxMap_eq_toSliceManifold_of_mem_range` and
  `SliceManifold.exists_flowBoxMap_eq_toSliceManifold` (**local form**): near `y₀ ∈ S`, for any
  regular chart `ψ` whose restricted chart passes through `y₀(r₀)`, there are an open `V ∋ y₀` and
  an injective local diffeomorphism `θ : S → M'_ψ` on `V`, **independent of `r`**, with
  `Φ_r = ι_ψ ∘ θ` on `V` for every `r ∈ ψ.openTimes` at which `S` survives (and
  `y(r) = ψ(θ y, r)` for `y ∈ V`, `r ∈ ψ.openTimes`). Here `ι_ψ = ψ.toSliceManifold`.
- `SliceManifold.isLocalDiffeomorph_flowBoxMap`, `SliceManifold.contMDiff_flowBoxMap`: `Φ_r` is a
  smooth local diffeomorphism on the `Opens` subtype `S` (a global local diffeomorphism, as DG's
  `localPullMetric` needs; decision D5).
- `SliceManifold.isOpenEmbedding_flowBoxMap`, `SliceManifold.isOpen_range_flowBoxMap`: `Φ_r` is an
  open embedding with open image.
- `SliceManifold.sigmaCompactSpace_opens`: open sets of the slice manifold are σ-compact under
  `hI`, `hIn` (the remaining carrier instance of a regular chart on `S`; the charted-space,
  manifold and T2 instances are Mathlib's instances on `Opens`).

## Proof of the local form

Write `y₀ = ι_{φ₀}(c₀)` with `φ₀ = regularChartAt y₀`, `c₀ = pointAt y₀`. FB-2's chart form
`exists_flowBoxRep_chart` (IC-52), over the segment `uIcc t r₀` on which `y₀` survives, gives an
open `V' ∋ c₀` and an injective local diffeomorphism `θ'` on `V'` with `φ₀(c, t)(r) = ψ(θ' c, r)`
for `c ∈ V'` and every `r ∈ ψ.openTimes`. Then `θ = θ' ∘ ι_{φ₀}⁻¹ ∘ val` and `V = ι_{φ₀}(V') ∩ S`.
Since the representation holds at every time of `ψ.openTimes`, no chaining of charts over a
compact interval is needed: every statement about `Φ_r` is local in `y₀` for one `r`.
-/

open Set Filter Topology TopologicalSpace
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

namespace SliceManifold

variable (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **The position at time `r` of a point of the slice manifold lies in the slice manifold at
time `r`, in the same dimension**: if `y ∈ SliceManifold F t n` survives until `r`, then `y(r)`
is a regular point at time `r` in the range of an `n`-dimensional restricted regular chart. (Its
regularity is that of every point of `R`; the dimension is constant along the worldline,
`dim_eq_of_survivalPoint_mem_range`, read in the chart `regularChartAt y` at time `t`.) -/
theorem survivalPoint_mem (y : SliceManifold F t n) {r : ℝ}
    (hr : r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart)) :
    ((((F.regularPartSpacetime hI hIn hcompat).survivalPoint y r : F.regularPart) :
        F.SpaceTime).time : ℝ) = r ∧
      ∃ φ : F.RegularChart, φ.dim = n ∧
        (F.regularPartSpacetime hI hIn hcompat).survivalPoint y r ∈
          range φ.toRegularPartChart := by
  set 𝓢 := F.regularPartSpacetime hI hIn hcompat
  refine ⟨𝓢.time_survivalPoint hr, ?_⟩
  obtain ⟨φ, hφ, hx⟩ := (𝓢.survivalPoint y r).2
  have hmem := φ.mem_range_toRegularPartChart hφ hx
  refine ⟨φ, ?_, hmem⟩
  have hy : y.regularChartAt.toRegularPartChart
      (y.pointAt, ⟨t, y.mem_openTimes_regularChartAt⟩) = (y : F.regularPart) :=
    congrArg val y.toSliceManifold_pointAt
  have hdim : y.regularChartAt.dim = φ.dim :=
    RicciFlowSpacetime.dim_eq_of_survivalPoint_mem_range (𝓢 := 𝓢) ⟨y.regularChartAt, rfl⟩
      y.mem_openTimes_regularChartAt y.pointAt (by rw [hy]; exact hr) ⟨φ, rfl⟩
      (by rw [hy]; exact hmem)
  exact hdim.symm.trans y.dim_regularChartAt

/-- **The position at time `r` as a point of the slice manifold**: if `y ∈ SliceManifold F t n`
survives until `r`, some `w ∈ SliceManifold F r n` has `w = y(r)` in the regular part. -/
theorem exists_survivalPoint_eq (y : SliceManifold F t n) {r : ℝ}
    (hr : r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart)) :
    ∃ w : SliceManifold F r n,
      (w : F.regularPart) = (F.regularPartSpacetime hI hIn hcompat).survivalPoint y r :=
  ⟨⟨_, survivalPoint_mem hI hIn hcompat y hr⟩, rfl⟩

/-- **The flow-box map** `Φ_r : S → SliceManifold F r n`, `y ↦ y(r)` (lane FB-4): for an open set
`S` of the slice manifold at time `t` all of whose points survive until `r`, each point is sent to
its position at time `r` along its integral curve of `∂_𝔱` (`survivalPoint` of the regular-part
spacetime). -/
def flowBoxMap (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (y : S) : SliceManifold F r n :=
  ⟨(F.regularPartSpacetime hI hIn hcompat).survivalPoint ((y : SliceManifold F t n) :
      F.regularPart) r, survivalPoint_mem hI hIn hcompat (y : SliceManifold F t n) (hr _ y.2)⟩

/-- The point of the regular part underlying `Φ_r(y)` is `y(r)`. -/
@[simp] theorem coe_flowBoxMap (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (y : S) :
    (flowBoxMap hI hIn hcompat S r hr y : F.regularPart) =
      (F.regularPartSpacetime hI hIn hcompat).survivalPoint
        ((y : SliceManifold F t n) : F.regularPart) r :=
  rfl

/-- **At the initial time the flow-box map is the inclusion**: `Φ_t(y) = y`. -/
theorem flowBoxMap_self (S : Opens (SliceManifold F t n))
    (hr : ∀ y ∈ S, t ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart))
    (y : S) : flowBoxMap hI hIn hcompat S t hr y = y := by
  refine ext ?_
  have h := (F.regularPartSpacetime hI hIn hcompat).survivalPoint_time
    ((y : SliceManifold F t n) : F.regularPart)
  rw [show (F.regularPartSpacetime hI hIn hcompat).time
      ((y : SliceManifold F t n) : F.regularPart) = t from (y : SliceManifold F t n).time_val] at h
  exact h

/-- **The flow-box map is injective**: two points of `S` with the same position at time `r` are
equal (uniqueness of integral curves of `∂_𝔱`, `eq_of_survivalPoint_eq`). -/
theorem injective_flowBoxMap (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart)) :
    Function.Injective (flowBoxMap hI hIn hcompat S r hr) := by
  intro y y' h
  have h' := congrArg val h
  exact Subtype.ext (ext (RicciFlowSpacetime.eq_of_survivalPoint_eq
    ((y : SliceManifold F t n).time_val.trans (y' : SliceManifold F t n).time_val.symm)
    (hr _ y.2) (hr _ y'.2) h'))

/-- **The local form of the flow-box map, in a given chart** (lane FB-4). Let `y₀ ∈ S` survive
until `r₀`, and let `ψ` be a regular chart whose restricted chart passes through `y₀(r₀)`. Then
`r₀ ∈ ψ.openTimes`, `dim ψ = n`, and there are an open `V ∋ y₀` of `S` and a map `θ : S → M'_ψ`,
an injective local diffeomorphism on `V`, such that every `y ∈ V` survives until every time `r`
of `ψ.openTimes` with `y(r) = ψ(θ y, r)`; in particular `Φ_r = ι_ψ ∘ θ` on `V` for every
`r ∈ ψ.openTimes` until which all of `S` survives. The map `θ` does not depend on `r`. -/
theorem exists_flowBoxMap_eq_toSliceManifold_of_mem_range {S : Opens (SliceManifold F t n)}
    (y₀ : S) {r₀ : ℝ}
    (hr₀ : r₀ ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      ((y₀ : SliceManifold F t n) : F.regularPart))
    (ψ : F.RegularChart)
    (hψ : (F.regularPartSpacetime hI hIn hcompat).survivalPoint
      ((y₀ : SliceManifold F t n) : F.regularPart) r₀ ∈ range ψ.toRegularPartChart) :
    ∃ (_ : r₀ ∈ ψ.openTimes) (hn : ψ.dim = n) (V : Set S) (θ : S → ψ.Carrier),
      IsOpen V ∧ y₀ ∈ V ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 ψ.dim) ∞ θ V ∧ InjOn θ V ∧
      (∀ y ∈ V, ∀ r (hr : r ∈ ψ.openTimes),
        r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
          ((y : SliceManifold F t n) : F.regularPart) ∧
        (F.regularPartSpacetime hI hIn hcompat).survivalPoint
          ((y : SliceManifold F t n) : F.regularPart) r =
            ψ.toRegularPartChart (θ y, ⟨r, hr⟩)) ∧
      ∀ r (hrψ : r ∈ ψ.openTimes)
        (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
          (y : F.regularPart)), ∀ y ∈ V,
        flowBoxMap hI hIn hcompat S r hr y = ψ.toSliceManifold hrψ hn (θ y) := by
  set 𝓢 := F.regularPartSpacetime hI hIn hcompat with h𝓢
  set z₀ : SliceManifold F t n := y₀.1 with hz₀def
  set φ₀ := z₀.regularChartAt
  have ht₀ : t ∈ φ₀.openTimes := z₀.mem_openTimes_regularChartAt
  have hn₀ : φ₀.dim = n := z₀.dim_regularChartAt
  set c₀ := z₀.pointAt
  have hz₀ : φ₀.toSliceManifold ht₀ hn₀ c₀ = z₀ := z₀.toSliceManifold_pointAt
  have hx₀ : φ₀.toRegularPartChart (c₀, ⟨t, ht₀⟩) = (z₀ : F.regularPart) := congrArg val hz₀
  have htz : 𝓢.time (z₀ : F.regularPart) = t := z₀.time_val
  have hseg : uIcc t r₀ ⊆ 𝓢.survivalTimes (φ₀.toRegularPartChart (c₀, ⟨t, ht₀⟩)) := by
    have h0 := 𝓢.time_mem_survivalTimes (z₀ : F.regularPart)
    rw [htz] at h0
    rw [hx₀]
    exact (𝓢.ordConnected_survivalTimes _).uIcc_subset h0 hr₀
  obtain ⟨V', hV'o, hc₀V', θ', hθ', hθ'inj, hrep⟩ :=
    RicciFlowSpacetime.exists_flowBoxRep_chart (𝓢 := 𝓢) ⟨φ₀, rfl⟩ ht₀ c₀ ordConnected_uIcc
      left_mem_uIcc hseg right_mem_uIcc (φ := ψ.toRegularPartChart) ⟨ψ, rfl⟩
      (by rw [hx₀]; exact hψ)
  let θ₀ : φ₀.Carrier → ψ.Carrier := θ'
  have hθ₀ : IsLocalDiffeomorphOn (𝓡 φ₀.dim) (𝓡 ψ.dim) ∞ θ₀ V' := hθ'
  have hθ₀inj : InjOn θ₀ V' := hθ'inj
  have hr₀ψ : r₀ ∈ ψ.openTimes := by
    obtain ⟨⟨b, s⟩, hb⟩ := hψ
    have hs : (s : ℝ) = r₀ :=
      (ψ.toRegularPartChart.time_eq_of_apply_eq hb).symm.trans (𝓢.time_survivalPoint hr₀)
    exact hs ▸ s.2
  have hn : ψ.dim = n :=
    (RicciFlow.Geometry.dim_eq_of_isLocalDiffeomorphAt (hθ' ⟨c₀, hc₀V'⟩)).symm.trans hn₀
  have : Nonempty φ₀.Carrier := ⟨c₀⟩
  set ι₀ := φ₀.toSliceManifold ht₀ hn₀ with hι₀
  set e := φ₀.sliceManifoldPartialDiffeomorph ht₀ hn₀ with he
  have hsymm : ∀ c, e.symm (ι₀ c) = c := fun c =>
    φ₀.sliceManifoldPartialHomeomorph_symm_apply_toSliceManifold ht₀ hn₀ c
  have hesymm : ∀ c, IsLocalDiffeomorphAt (𝓡 n) (𝓡 φ₀.dim) ∞ e.symm (ι₀ c) := fun c =>
    e.symm.isLocalDiffeomorphAt (𝓡 n) (𝓡 φ₀.dim) ∞ (by
      change ι₀ c ∈ e.target
      rw [φ₀.sliceManifoldPartialDiffeomorph_target]
      exact mem_range_self c)
  have hval : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (Subtype.val : S → SliceManifold F t n) :=
    isLocalDiffeomorph_restrict_open (f := id) S
      ((Diffeomorph.refl (𝓡 n) (SliceManifold F t n) ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _)
  let θ : S → ψ.Carrier := fun y => θ₀ (e.symm (y : SliceManifold F t n))
  let V : Set S := Subtype.val ⁻¹' (ι₀ '' V')
  have hVo : IsOpen V :=
    ((φ₀.isOpenEmbedding_toSliceManifold ht₀ hn₀).isOpenMap V' hV'o).preimage
      continuous_subtype_val
  have hy₀V : y₀ ∈ V := ⟨c₀, hc₀V', hz₀⟩
  have hθV : ∀ y ∈ V, ∃ c ∈ V', ι₀ c = (y : SliceManifold F t n) ∧ θ y = θ₀ c := by
    rintro y ⟨c, hc, hcy⟩
    exact ⟨c, hc, hcy, show θ₀ (e.symm (y : SliceManifold F t n)) = θ₀ c from
      congrArg θ₀ (by rw [← hcy]; exact hsymm c)⟩
  have hθloc : IsLocalDiffeomorphOn (𝓡 n) (𝓡 ψ.dim) ∞ θ V := by
    rintro ⟨y, c, hc, hcy⟩
    have h2 : IsLocalDiffeomorphAt (𝓡 n) (𝓡 φ₀.dim) ∞ e.symm (y : SliceManifold F t n) :=
      hcy ▸ hesymm c
    have h3 : IsLocalDiffeomorphAt (𝓡 φ₀.dim) (𝓡 ψ.dim) ∞ θ₀
        (e.symm (y : SliceManifold F t n)) := by
      rw [← hcy, hsymm]
      exact hθ₀ ⟨c, hc⟩
    exact (hval y).comp _ _ (h2.comp _ _ h3)
  have hθinj : InjOn θ V := by
    intro y hy y' hy' h
    obtain ⟨c, hc, hcy, hθy⟩ := hθV y hy
    obtain ⟨c', hc', hcy', hθy'⟩ := hθV y' hy'
    rw [hθy, hθy'] at h
    exact Subtype.ext (by rw [← hcy, ← hcy', hθ₀inj hc hc' h])
  have hrepS : ∀ y ∈ V, ∀ r (hr : r ∈ ψ.openTimes),
      r ∈ 𝓢.survivalTimes ((y : SliceManifold F t n) : F.regularPart) ∧
        𝓢.survivalPoint ((y : SliceManifold F t n) : F.regularPart) r =
          ψ.toRegularPartChart (θ y, ⟨r, hr⟩) := by
    intro y hy r hr
    obtain ⟨c, hc, hcy, hθy⟩ := hθV y hy
    have hyc : ((y : SliceManifold F t n) : F.regularPart) =
        φ₀.toRegularPartChart (c, ⟨t, ht₀⟩) := by
      rw [← hcy]
      rfl
    rw [hθy, hyc]
    exact hrep c hc r hr
  exact ⟨hr₀ψ, hn, V, θ, hVo, hy₀V, hθloc, hθinj, hrepS,
    fun r hrψ hr y hy => ext (hrepS y hy r hrψ).2⟩

/-- **The local form of the flow-box map** (lane FB-4): near `y₀ ∈ S`, for `r₀` a survival time of
`y₀`, there are a regular chart `ψ` with `r₀ ∈ ψ.openTimes` and `dim ψ = n`, an open `V ∋ y₀` of
`S` and an injective local diffeomorphism `θ : S → M'_ψ` on `V`, independent of `r`, with
`y(r) = ψ(θ y, r)` for `y ∈ V`, `r ∈ ψ.openTimes`, and so `Φ_r = ι_ψ ∘ θ` on `V` for every
`r ∈ ψ.openTimes` until which all of `S` survives. (The chart is `regularChartAt` of `y₀(r₀)`.) -/
theorem exists_flowBoxMap_eq_toSliceManifold {S : Opens (SliceManifold F t n)} (y₀ : S)
    {r₀ : ℝ}
    (hr₀ : r₀ ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      ((y₀ : SliceManifold F t n) : F.regularPart)) :
    ∃ (ψ : F.RegularChart) (_ : r₀ ∈ ψ.openTimes) (hn : ψ.dim = n) (V : Set S)
      (θ : S → ψ.Carrier),
      IsOpen V ∧ y₀ ∈ V ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 ψ.dim) ∞ θ V ∧ InjOn θ V ∧
      (∀ y ∈ V, ∀ r (hr : r ∈ ψ.openTimes),
        r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
          ((y : SliceManifold F t n) : F.regularPart) ∧
        (F.regularPartSpacetime hI hIn hcompat).survivalPoint
          ((y : SliceManifold F t n) : F.regularPart) r =
            ψ.toRegularPartChart (θ y, ⟨r, hr⟩)) ∧
      ∀ r (hrψ : r ∈ ψ.openTimes)
        (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
          (y : F.regularPart)), ∀ y ∈ V,
        flowBoxMap hI hIn hcompat S r hr y = ψ.toSliceManifold hrψ hn (θ y) := by
  obtain ⟨φ, hφ, hx⟩ := ((F.regularPartSpacetime hI hIn hcompat).survivalPoint
    ((y₀ : SliceManifold F t n) : F.regularPart) r₀).2
  exact ⟨φ, exists_flowBoxMap_eq_toSliceManifold_of_mem_range hI hIn hcompat y₀ hr₀ φ
    (φ.mem_range_toRegularPartChart hφ hx)⟩

/-- **The flow-box map is a local diffeomorphism** (lane FB-4): `Φ_r : S → SliceManifold F r n` is
a smooth local diffeomorphism on the `Opens` subtype `S`, since near every point it is
`ι_ψ ∘ θ` (`exists_flowBoxMap_eq_toSliceManifold`). -/
theorem isLocalDiffeomorph_flowBoxMap (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart)) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (flowBoxMap hI hIn hcompat S r hr) := by
  intro y₀
  obtain ⟨ψ, hrψ, hn, V, θ, hVo, hy₀V, hθ, -, -, hΦ⟩ :=
    exists_flowBoxMap_eq_toSliceManifold hI hIn hcompat y₀ (hr _ y₀.2)
  refine DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq
    (g := ψ.toSliceManifold hrψ hn ∘ θ) ?_
    ((hθ ⟨y₀, hy₀V⟩).comp _ _ (ψ.isLocalDiffeomorph_toSliceManifold hrψ hn (θ y₀)))
  filter_upwards [hVo.mem_nhds hy₀V] with y hy
  exact hΦ r hrψ hr y hy

/-- **The flow-box map is smooth.** -/
theorem contMDiff_flowBoxMap (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart)) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (flowBoxMap hI hIn hcompat S r hr) :=
  (isLocalDiffeomorph_flowBoxMap hI hIn hcompat S r hr).contMDiff

/-- **The flow-box map is an open embedding**: an injective local diffeomorphism. -/
theorem isOpenEmbedding_flowBoxMap (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart)) :
    IsOpenEmbedding (flowBoxMap hI hIn hcompat S r hr) :=
  (isLocalDiffeomorph_flowBoxMap hI hIn hcompat S r hr).isLocalHomeomorph
    |>.isOpenEmbedding_of_injective (injective_flowBoxMap hI hIn hcompat S r hr)

/-- **The image of the flow-box map is open** in `SliceManifold F r n`. -/
theorem isOpen_range_flowBoxMap (S : Opens (SliceManifold F t n)) (r : ℝ)
    (hr : ∀ y ∈ S, r ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart)) :
    IsOpen (range (flowBoxMap hI hIn hcompat S r hr)) :=
  (isLocalDiffeomorph_flowBoxMap hI hIn hcompat S r hr).isOpen_range

include hI hIn in
/-- **Open sets of the slice manifold are σ-compact** when `I` is an interval with at least two
points: second countable (IC-50 `secondCountableTopology`) and locally compact. With Mathlib's
charted-space, manifold and Hausdorff instances on `Opens`, this is the last carrier instance
asked of a regular chart on `S`. A theorem, not an instance: `hI`, `hIn` are not found by instance
search. -/
theorem sigmaCompactSpace_opens (S : Opens (SliceManifold F t n)) : SigmaCompactSpace S :=
  have := secondCountableTopology (F := F) (t := t) (n := n) hI hIn
  have := S.isOpen.locallyCompactSpace
  inferInstance

end SliceManifold

end Bamler.MetricFlow

end
