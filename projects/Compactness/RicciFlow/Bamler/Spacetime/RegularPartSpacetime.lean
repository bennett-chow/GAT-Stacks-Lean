/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.Basic
import RicciFlow.Bamler.MetricFlow.RegularPart

/-!
# Regular charts as Ricci flow spacetime charts

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2:
the bridge from the regular charts of a metric flow (journal Definition 9.11, `RegularChart`) to
the product charts of a Ricci flow spacetime (journal Definition 9.1, `SpacetimeChart`), in
preparation for journal Theorem 9.12(a).

- `RegularChart.openTimes φ`: the relative interior in `I` of the chart interval `I'`, the times
  `t ∈ I'` with `I' ∈ 𝓝[I] t`. It is an interval open in `I`.
- `RegularChart.toSpacetimeChart φ`: the restriction of `φ` to `M' × openTimes φ`, a product chart
  of the space-time `𝒳` (natural topology) with time function `𝔱`. Its range contains every point
  at which `φ` witnesses regularity (`RegularChart.mem_range_toSpacetimeChart`) and consists of
  regular points (`RegularChart.range_toSpacetimeChart_subset_regularPart`).
- `RegularChart.toRegularPartChart φ`: the same chart with values in the regular part `R`.
- `regularPartSpacetime hI hIn hcompat`: **journal Theorem 9.12(a) modulo Claim 9.12.1.** If any
  two regular charts are compatible as product charts (smooth, `∂_𝔱`-preserving, slice-wise
  isometric transitions: the content of Claim 9.12.1 together with Myers–Steenrod), then `R`, with
  the restricted regular charts as atlas, is a Ricci flow spacetime over the non-degenerate
  interval `I`, with time function `𝔱`. Hausdorffness of `R` is `t2Space_regularPart` (P-9R);
  no `H`-concentration is used. Second countability of `R` (also part of Theorem 9.12(a)) is
  not addressed here.

The restriction to the relative interior is needed because a chart interval `I' = [a, b]` with
`a` interior to `I` would create boundary at an interior time; points of `R` are covered anyway,
since Definition 9.11 asks `I'` to be a neighbourhood of `𝔱(x)` in `I`.
-/

open Set Filter Topology
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

namespace RegularChart

variable (φ : F.RegularChart)

/-- The relative interior in `I` of the chart interval: the times `t ∈ I'` at which `I'` is a
neighbourhood of `t` in `I`. -/
def openTimes : Set ℝ :=
  {t | t ∈ φ.times ∧ φ.times ∈ 𝓝[I] t}

theorem openTimes_subset : φ.openTimes ⊆ φ.times :=
  fun _ ht => ht.1

theorem openTimes_mem_nhdsWithin : ∀ t ∈ φ.openTimes, φ.openTimes ∈ 𝓝[I] t := by
  rintro t ⟨-, ht⟩
  obtain ⟨u, hu, htu, hsub⟩ := mem_nhdsWithin.1 ht
  exact mem_nhdsWithin.2
    ⟨u, hu, htu, fun t' ht' => ⟨hsub ht', mem_nhdsWithin.2 ⟨u, hu, ht'.1, hsub⟩⟩⟩

theorem ordConnected_openTimes : φ.openTimes.OrdConnected := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ t ht => ⟨φ.ordConnected_times.out ht₁.1 ht₂.1 ht, ?_⟩⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h₁
  · exact ht₁.2
  rcases eq_or_lt_of_le ht.2 with rfl | h₂
  · exact ht₂.2
  refine mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds h₁ h₂) fun s hs => ?_)
  exact φ.ordConnected_times.out ht₁.1 ht₂.1 (Ioo_subset_Icc_self hs)

theorem isOpen_preimage_openTimes : IsOpen (((↑) : φ.times → ℝ) ⁻¹' φ.openTimes) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  rw [mem_nhds_subtype_iff_nhdsWithin, image_preimage_eq_inter_range, Subtype.range_coe]
  exact inter_mem (nhdsWithin_mono _ φ.times_subset (φ.openTimes_mem_nhdsWithin t ht))
    self_mem_nhdsWithin

/-- **A regular chart restricted to the relative interior of its interval is a product chart** of
the space-time `𝒳` with its natural topology and time function `𝔱` (journal Definitions 9.1 and
9.11). -/
def toSpacetimeChart : SpacetimeChart I F.SpaceTime fun x => (x.time : ℝ) where
  dim := φ.dim
  Carrier := φ.Carrier
  times := φ.openTimes
  ordConnected_times := φ.ordConnected_openTimes
  times_subset := φ.openTimes_subset.trans φ.times_subset
  times_mem_nhdsWithin := φ.openTimes_mem_nhdsWithin
  metric := φ.metric
  isRicciFlowOn := φ.isRicciFlowOn.mono φ.openTimes_subset
  toFun := φ.toSpaceTime ∘ Prod.map id (inclusion φ.openTimes_subset)
  isOpenEmbedding := φ.isOpenEmbedding_toSpaceTime.comp
    (IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inclusion _ φ.isOpen_preimage_openTimes))
  time_toFun _ := rfl

@[simp] theorem toSpacetimeChart_apply (p : φ.Carrier × φ.openTimes) :
    φ.toSpacetimeChart p = φ.toSpaceTime (p.1, inclusion φ.openTimes_subset p.2) :=
  rfl

theorem toSpacetimeChart_dim : φ.toSpacetimeChart.dim = φ.dim :=
  rfl

theorem toSpacetimeChart_metric : φ.toSpacetimeChart.metric = φ.metric :=
  rfl

/-- A point at which `φ` witnesses regularity (journal Definition 9.11 (1) and the neighbourhood
condition) lies in the range of the restricted chart. -/
theorem mem_range_toSpacetimeChart {x : F.SpaceTime} (hφ : φ.times ∈ 𝓝[I] (x.time : ℝ))
    (hx : x ∈ range φ.toSpaceTime) : x ∈ range φ.toSpacetimeChart := by
  obtain ⟨⟨y, s⟩, rfl⟩ := hx
  exact ⟨(y, ⟨s, s.2, hφ⟩), rfl⟩

/-- The restricted chart consists of regular points. -/
theorem range_toSpacetimeChart_subset_regularPart :
    range φ.toSpacetimeChart ⊆ F.regularPart := by
  rintro _ ⟨p, rfl⟩
  exact φ.isRegularPoint (p.1, inclusion φ.openTimes_subset p.2) p.2.2.2

theorem toSpacetimeChart_mem_regularPart (p : φ.Carrier × φ.openTimes) :
    φ.toSpacetimeChart p ∈ F.regularPart :=
  φ.range_toSpacetimeChart_subset_regularPart ⟨p, rfl⟩

/-- **The restricted regular chart as a product chart of the regular part `R`**, with time
function `𝔱`. -/
def toRegularPartChart : SpacetimeChart I F.regularPart fun x => (x.1.time : ℝ) where
  dim := φ.dim
  Carrier := φ.Carrier
  times := φ.openTimes
  ordConnected_times := φ.ordConnected_openTimes
  times_subset := φ.openTimes_subset.trans φ.times_subset
  times_mem_nhdsWithin := φ.openTimes_mem_nhdsWithin
  metric := φ.metric
  isRicciFlowOn := φ.isRicciFlowOn.mono φ.openTimes_subset
  toFun := codRestrict φ.toSpacetimeChart F.regularPart φ.toSpacetimeChart_mem_regularPart
  isOpenEmbedding := by
    refine ⟨φ.toSpacetimeChart.isOpenEmbedding.isEmbedding.codRestrict _ _, ?_⟩
    have hopen : IsOpen (((↑) : F.regularPart → F.SpaceTime) ⁻¹' range φ.toSpacetimeChart) :=
      φ.toSpacetimeChart.isOpen_range.preimage continuous_subtype_val
    convert hopen using 1
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩
  time_toFun _ := rfl

@[simp] theorem coe_toRegularPartChart_apply (p : φ.Carrier × φ.openTimes) :
    (φ.toRegularPartChart p : F.SpaceTime) = φ.toSpacetimeChart p :=
  rfl

theorem toRegularPartChart_metric : φ.toRegularPartChart.metric = φ.metric :=
  rfl

/-- Every regular point lies in the range of the restricted chart of each regular chart that
witnesses its regularity. -/
theorem mem_range_toRegularPartChart {x : F.regularPart}
    (hφ : φ.times ∈ 𝓝[I] ((x : F.SpaceTime).time : ℝ))
    (hx : (x : F.SpaceTime) ∈ range φ.toSpaceTime) :
    x ∈ range φ.toRegularPartChart := by
  obtain ⟨p, hp⟩ := φ.mem_range_toSpacetimeChart hφ hx
  exact ⟨p, Subtype.ext hp⟩

end RegularChart

/-- **Journal Theorem 9.12(a) modulo Claim 9.12.1: the regular part is a Ricci flow spacetime.**
Let `I` be a non-degenerate interval. If any two regular charts, restricted to the relative
interiors of their intervals, are compatible product charts (smooth, `∂_𝔱`-preserving,
slice-wise isometric transitions; Claim 9.12.1 with Myers–Steenrod), then the regular part `R`
with these charts is a Ricci flow spacetime over `I` with time function `𝔱`. -/
def regularPartSpacetime (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart) :
    RicciFlowSpacetime I F.regularPart where
  time x := (x.1.time : ℝ)
  atlas := range RegularChart.toRegularPartChart
  exists_mem_range x := by
    obtain ⟨φ, hφ, hx⟩ := x.2
    exact ⟨φ.toRegularPartChart, ⟨φ, rfl⟩, φ.mem_range_toRegularPartChart hφ hx⟩
  compatible := by
    rintro _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩
    exact hcompat φ ψ
  t2Space := inferInstance
  ordConnected := hI
  nontrivial _ := hIn

theorem regularPartSpacetime_time {hI : I.OrdConnected} {hIn : I.Nontrivial}
    {hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart}
    (x : F.regularPart) :
    (F.regularPartSpacetime hI hIn hcompat).time x = ((x : F.SpaceTime).time : ℝ) :=
  rfl

theorem regularPartSpacetime_atlas {hI : I.OrdConnected} {hIn : I.Nontrivial}
    {hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart} :
    (F.regularPartSpacetime hI hIn hcompat).atlas = range RegularChart.toRegularPartChart :=
  rfl

end Bamler.MetricFlow

end
