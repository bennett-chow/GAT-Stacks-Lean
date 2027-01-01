/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ComparisonAmbient
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindow
import RicciFlow.Bamler.MetricFlow.PairConvergenceWithin
import Mathlib.Topology.MetricSpace.Gluing
/-! # Extending a correspondence to every actual time
Journal Remark 6.2. A correspondence can always be extended so that its ambient time set
contains the limit domain `I∞` and every flow is embedded at each of its actual times there: at
each ambient time, take the disjoint union with unit gaps (the gap union) of the original
ambient slice and of every flow slice, and embed each flow through the original ambient slice
where it was embedded and through its own component otherwise. The original embeddings factor
through an ambient isometry, so within-distances can only decrease; with a null enlargement of
the ambient time set, convergence within the correspondence is unchanged, for every retained set
at once.

The gap union is Mathlib's disjoint-union metric `Metric.Sigma.metricSpace`: each component keeps
its metric, and two points of distinct components are at distance the sum of their distances to
the basepoints of their components plus one, so at least one. It is not a wedge sum, in which
the basepoints would be identified. The unit gap is used by the converse in
`CorrespondenceFullExtensionLaws` (`SeparatedOff`).

The declarations had `wedge` names before 2026-11-01 (`wedgeComponent`, `WedgeFiber`,
`wedgeAmbient`, `wedgeSlice`, `wedgeExtension`, `ambientEmbeddingWedgeExtension` and their
lemmas); those names are deprecated aliases.
-/
open MeasureTheory Set Filter
open scoped ENNReal Topology
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}

/-- The components of the gap-union fiber at an ambient time: the original ambient slice, and
every flow slice at that time. -/
def gapUnionComponent (C : Correspondence.{u, v} F A) (t : A) :
    Option {i : ι // (t : ℝ) ∈ I i} → Type (max u v)
  | none => ULift.{u} (C.Space t)
  | some i => ULift.{v} ((F i.1).Slice ⟨t, i.2⟩)

/-- The inherited metric on each gap-union component. -/
instance gapUnionComponent.metricSpace (C : Correspondence.{u, v} F A) (t : A) :
    (k : Option {i : ι // (t : ℝ) ∈ I i}) → MetricSpace (C.gapUnionComponent t k)
  | none => inferInstanceAs (MetricSpace (ULift (C.Space t)))
  | some i => inferInstanceAs (MetricSpace (ULift ((F i.1).Slice ⟨t, i.2⟩)))

/-- The gap-union fiber at an ambient time: the disjoint union of its components. -/
abbrev GapUnionFiber (C : Correspondence.{u, v} F A) (t : A) : Type (max w u v) :=
  Σ k, C.gapUnionComponent t k

/-- The gap-union fiber carries the disjoint-union metric `Metric.Sigma.metricSpace`: points of
distinct components are at distance at least one. -/
instance GapUnionFiber.metricSpace (C : Correspondence.{u, v} F A) (t : A) :
    MetricSpace (C.GapUnionFiber t) :=
  Metric.Sigma.metricSpace

/-- The original ambient slice includes isometrically into the gap-union fiber. -/
def gapUnionAmbient (C : Correspondence.{u, v} F A) (t : A) (z : C.Space t) : C.GapUnionFiber t :=
  ⟨none, ULift.up z⟩

theorem isometry_gapUnionAmbient (C : Correspondence.{u, v} F A) (t : A) :
    Isometry (C.gapUnionAmbient t) :=
  (Metric.Sigma.isometry_mk (E := C.gapUnionComponent t) none).comp
    (Isometry.of_dist_eq fun _ _ => rfl)

/-- Each flow slice includes isometrically into the gap-union fiber. -/
def gapUnionSlice (C : Correspondence.{u, v} F A) (t : A) (i : ι) (hi : (t : ℝ) ∈ I i)
    (x : (F i).Slice ⟨t, hi⟩) : C.GapUnionFiber t :=
  ⟨some ⟨i, hi⟩, ULift.up x⟩

theorem isometry_gapUnionSlice (C : Correspondence.{u, v} F A) (t : A) (i : ι)
    (hi : (t : ℝ) ∈ I i) : Isometry (C.gapUnionSlice t i hi) :=
  (Metric.Sigma.isometry_mk (E := C.gapUnionComponent t) (some ⟨i, hi⟩)).comp
    (Isometry.of_dist_eq fun _ _ => rfl)

open Classical in
/-- Journal Remark 6.2: the gap-union extension embeds every flow at every one of its actual times
in the ambient time set, through the original embedding where it was defined. -/
def gapUnionExtension (C : Correspondence.{u, v} F A) : Correspondence.{u, max w u v} F A where
  Space := C.GapUnionFiber
  metric := GapUnionFiber.metricSpace C
  times i := I i ∩ A
  subset_domain _ := inter_subset_left
  subset_ambient _ := inter_subset_right
  embedding i t x :=
    if h : (t : ℝ) ∈ C.times i then C.gapUnionAmbient _ (C.embedding i ⟨t, h⟩ x)
    else C.gapUnionSlice ⟨t, t.2.2⟩ i t.2.1 x
  isometry_embedding i t := by
    by_cases h : (t : ℝ) ∈ C.times i
    · simp only [h, dite_true]
      exact (C.isometry_gapUnionAmbient _).comp (C.isometry_embedding i ⟨t, h⟩)
    · simp only [h, dite_false]
      exact C.isometry_gapUnionSlice ⟨t, t.2.2⟩ i t.2.1

@[simp] theorem gapUnionExtension_times (C : Correspondence.{u, v} F A) (i : ι) :
    C.gapUnionExtension.times i = I i ∩ A := rfl

/-- The original correspondence embeds into its gap-union extension through the inclusion of the
original ambient slices. -/
def ambientEmbeddingGapUnionExtension (C : Correspondence.{u, v} F A) :
    AmbientEmbedding C C.gapUnionExtension where
  times_subset i _ ht := ⟨C.subset_domain i ht, C.subset_ambient i ht⟩
  map := C.gapUnionAmbient
  isometry_map := C.isometry_gapUnionAmbient
  map_embedding i t x := by
    classical
    change _ = if h : (t : ℝ) ∈ C.times i then C.gapUnionAmbient _ (C.embedding i ⟨t, h⟩ x)
      else C.gapUnionSlice ⟨t, C.subset_ambient i t.2⟩ i (C.subset_domain i t.2) x
    simp only [t.2, dite_true]

/-- The gap-union extension can only decrease within-distances. -/
theorem fDistanceWithin_gapUnionExtension_le (C : Correspondence.{u, v} F A) {i j : ι}
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow) (J : Set ℝ) :
    C.gapUnionExtension.fDistanceWithin i j μ ν J ≤ C.fDistanceWithin i j μ ν J :=
  C.ambientEmbeddingGapUnionExtension.fDistanceWithin_le

/-- Journal Remark 6.2: the full extension of a correspondence over the ambient times `B ⊇ A`:
enlarge the ambient time set, then embed every flow at all of its actual times in `B`. -/
def fullExtension (C : Correspondence.{u, v} F A) {B : Set ℝ} (hAB : A ⊆ B) :
    Correspondence.{u, max w u v} F B :=
  (C.extendAmbient hAB).gapUnionExtension

@[simp] theorem fullExtension_times (C : Correspondence.{u, v} F A) {B : Set ℝ} (hAB : A ⊆ B)
    (i : ι) : (C.fullExtension hAB).times i = I i ∩ B := rfl

/-- A null full extension can only decrease within-distances. -/
theorem fDistanceWithin_fullExtension_le (C : Correspondence.{u, v} F A) {B : Set ℝ}
    (hAB : A ⊆ B) (hnull : volume (B \ A) = 0) {i j : ι} (μ : (F i).ConjugateHeatFlow)
    (ν : (F j).ConjugateHeatFlow) (J : Set ℝ) :
    (C.fullExtension hAB).fDistanceWithin i j μ ν J ≤ C.fDistanceWithin i j μ ν J :=
  ((C.extendAmbient hAB).fDistanceWithin_gapUnionExtension_le μ ν J).trans
    (fDistanceWithin_extendAmbient_le hAB hnull)

/-! The former `wedge` names (until 2026-11-01). The definition aliases `wedgeComponent`,
`WedgeFiber` (like the `abbrev` it named), `wedgeAmbient`, `wedgeSlice`, `wedgeExtension` and
`ambientEmbeddingWedgeExtension` are reducible, so instance search and `simp` see through them to
the `gapUnion` names: for example `MetricSpace (C.wedgeComponent t k)` is found, and `simp`
rewrites `C.wedgeExtension.times i` by `gapUnionExtension_times` (or by the alias
`wedgeExtension_times`). The instance aliases `wedgeComponent.metricSpace` and
`WedgeFiber.metricSpace` are not instances (instance search uses the `gapUnion` instances), and
the lemma alias `wedgeExtension_times` is not a `simp` lemma. -/

@[deprecated (since := "2026-11-01"), reducible] alias wedgeComponent := gapUnionComponent
@[deprecated (since := "2026-11-01")]
alias wedgeComponent.metricSpace := gapUnionComponent.metricSpace
@[deprecated (since := "2026-11-01"), reducible] alias WedgeFiber := GapUnionFiber
@[deprecated (since := "2026-11-01")] alias WedgeFiber.metricSpace := GapUnionFiber.metricSpace
@[deprecated (since := "2026-11-01"), reducible] alias wedgeAmbient := gapUnionAmbient
@[deprecated (since := "2026-11-01")] alias isometry_wedgeAmbient := isometry_gapUnionAmbient
@[deprecated (since := "2026-11-01"), reducible] alias wedgeSlice := gapUnionSlice
@[deprecated (since := "2026-11-01")] alias isometry_wedgeSlice := isometry_gapUnionSlice
@[deprecated (since := "2026-11-01"), reducible] alias wedgeExtension := gapUnionExtension
@[deprecated (since := "2026-11-01")] alias wedgeExtension_times := gapUnionExtension_times
@[deprecated (since := "2026-11-01"), reducible]
alias ambientEmbeddingWedgeExtension := ambientEmbeddingGapUnionExtension
@[deprecated (since := "2026-11-01")]
alias fDistanceWithin_wedgeExtension_le := fDistanceWithin_gapUnionExtension_le
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Journal Remark 6.2: the full extension of the correspondence over `A ∪ I∞` embeds every
pair at each of its actual times there, and convergence within the original correspondence,
uniformly over any retained set, persists within the extension. -/
theorem ConvergesWithin.fullExtension (h : ConvergesWithin P C J) :
    ConvergesWithin P (C.fullExtension (subset_union_left : A ⊆ A ∪ I none)) J := by
  refine (convergesWithin_iff _ _ _).mpr
    ⟨by rw [sdiff_eq_empty.mpr subset_union_right, measure_empty], ?_⟩
  have hnull : volume ((A ∪ I none) \ A) = 0 :=
    measure_mono_null (fun t (ht : t ∈ (A ∪ I none) \ A) =>
      (⟨ht.1.resolve_left ht.2, ht.2⟩ : t ∈ I none \ A)) h.1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2 (fun _ => zero_le)
    fun _ => C.fDistanceWithin_fullExtension_le _ hnull _ _ _
end Bamler.MetricFlowPair
