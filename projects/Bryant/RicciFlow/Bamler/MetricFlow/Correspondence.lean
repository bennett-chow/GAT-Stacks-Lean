/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Basic
import Mathlib.Topology.MetricSpace.Isometry
/-! # Correspondences of metric flows
Journal Definition 5.4: actual isometric embeddings of indexed flow slices into
arbitrary metric ambient slices, on specified subdomains of time. No completeness,
separability, concentration, or continuity in time is imposed on the ambient.
Time restrictions and arbitrary reindexing retain the actual embeddings.
-/
open MeasureTheory ProbabilityTheory Set
universe u v w w' w''
noncomputable section
namespace Bamler.MetricFlow
/-- An indexed family of metric flows realized by actual isometric embeddings on
specified time subdomains into common metric ambient slices. -/
structure Correspondence {ι : Type w} {I : ι → Set ℝ}
    (F : ∀ i, MetricFlow.{u} (I i)) (A : Set ℝ) where
  /-- The ambient metric slice at each ambient time. -/
  Space : A → Type v
  /-- The metric structure of each ambient slice. -/
  metric : ∀ t, MetricSpace (Space t)
  /-- The times at which each flow is embedded. -/
  times : ι → Set ℝ
  /-- Every embedded time belongs to that flow's actual time domain. -/
  subset_domain : ∀ i, times i ⊆ I i
  /-- Every embedded time belongs to the ambient time domain. -/
  subset_ambient : ∀ i, times i ⊆ A
  /-- The actual map of each embedded flow slice into its common ambient slice. -/
  embedding : ∀ (i : ι) (t : times i),
    (F i).Slice ⟨t, subset_domain i t.2⟩ → Space ⟨t, subset_ambient i t.2⟩
  /-- Every specified embedding preserves the metric. -/
  isometry_embedding : ∀ i t, Isometry (embedding i t)
attribute [instance] Correspondence.metric
namespace Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
  {A B : Set ℝ}
/-- Use the canonical Borel measurable structure on the ambient slices. -/
instance instMeasurableSpace (C : Correspondence.{u, v} F A) (t : A) :
    MeasurableSpace (C.Space t) := borel (C.Space t)
/-- The canonical measurable structure is Borel. -/
instance instBorelSpace (C : Correspondence.{u, v} F A) (t : A) :
    BorelSpace (C.Space t) := ⟨rfl⟩
/-- Every indexed flow has an embedding at every time in the specified set. -/
def IsFullyDefinedOn (C : Correspondence.{u, v} F A) (J : Set ℝ) : Prop :=
  ∀ i, J ⊆ C.times i
/-- The actual slice embeddings are continuous. -/
theorem continuous_embedding (C : Correspondence.{u, v} F A) (i : ι) (t : C.times i) :
    Continuous (C.embedding i t) := (C.isometry_embedding i t).continuous
/-- The actual slice embeddings are Borel measurable. -/
theorem measurable_embedding (C : Correspondence.{u, v} F A) (i : ι) (t : C.times i) :
    Measurable (C.embedding i t) := (C.continuous_embedding i t).measurable
/-- The complete flow slices have closed isometric images in the ambient. -/
theorem isClosedEmbedding_embedding (C : Correspondence.{u, v} F A)
    (i : ι) (t : C.times i) : Topology.IsClosedEmbedding (C.embedding i t) :=
  (C.isometry_embedding i t).isClosedEmbedding
/-- Restrict the ambient time set, intersecting each actual embedding domain. -/
def restrictTime (C : Correspondence.{u, v} F A) (hBA : B ⊆ A) :
    Correspondence.{u, v} F B where
  Space t := C.Space ⟨t, hBA t.2⟩
  metric _ := C.metric _
  times i := C.times i ∩ B
  subset_domain i := inter_subset_left.trans (C.subset_domain i)
  subset_ambient _ := inter_subset_right
  embedding i t := C.embedding i ⟨t, t.2.1⟩
  isometry_embedding i t := C.isometry_embedding i ⟨t, t.2.1⟩
/-- Pull back an indexed correspondence along any index map, retaining its maps. -/
def reindex (C : Correspondence.{u, v} F A) {κ : Type w'} (f : κ → ι) :
    Correspondence.{u, v} (fun k => F (f k)) A where
  Space := C.Space
  metric := C.metric
  times k := C.times (f k)
  subset_domain k := C.subset_domain (f k)
  subset_ambient k := C.subset_ambient (f k)
  embedding k := C.embedding (f k)
  isometry_embedding k := C.isometry_embedding (f k)
/-- Keep only a specified subset of indices. -/
def restrictIndices (C : Correspondence.{u, v} F A) (S : Set ι) :
    Correspondence.{u, v} (fun k : S => F k) A := C.reindex Subtype.val
/-- Time restriction gives the exact intersection of actual embedding times. -/
@[simp] theorem restrictTime_times (C : Correspondence.{u, v} F A) (hBA : B ⊆ A) (i : ι) :
    (C.restrictTime hBA).times i = C.times i ∩ B := rfl
/-- Time restriction retains the actual slice embedding. -/
@[simp] theorem restrictTime_embedding (C : Correspondence.{u, v} F A) (hBA : B ⊆ A)
    (i : ι) (t : (C.times i ∩ B : Set ℝ)) :
    (C.restrictTime hBA).embedding i t = C.embedding i ⟨t, t.2.1⟩ := rfl
/-- Reindexing retains the original time domain at the selected index. -/
@[simp] theorem reindex_times (C : Correspondence.{u, v} F A) {κ : Type w'}
    (f : κ → ι) (k : κ) : (C.reindex f).times k = C.times (f k) := rfl
/-- Reindexing retains the actual slice embedding. -/
@[simp] theorem reindex_embedding (C : Correspondence.{u, v} F A) {κ : Type w'}
    (f : κ → ι) (k : κ) (t : C.times (f k)) :
    (C.reindex f).embedding k t = C.embedding (f k) t := rfl
/-- Identity reindexing is the original correspondence. -/
@[simp] theorem reindex_id (C : Correspondence.{u, v} F A) : C.reindex id = C := rfl
/-- Successive reindexing is reindexing by the composite index map. -/
theorem reindex_comp (C : Correspondence.{u, v} F A) {κ : Type w'} {τ : Type w''}
    (f : κ → ι) (g : τ → κ) : (C.reindex f).reindex g = C.reindex (f ∘ g) := rfl
/-- Full definition implies inclusion in every original flow domain. -/
theorem IsFullyDefinedOn.subset_domain {C : Correspondence.{u, v} F A} {J : Set ℝ}
    (h : C.IsFullyDefinedOn J) (i : ι) : J ⊆ I i := (h i).trans (C.subset_domain i)
/-- For a nonempty family, full definition implies inclusion in the ambient domain. -/
theorem IsFullyDefinedOn.subset_ambient [Nonempty ι] {C : Correspondence.{u, v} F A}
    {J : Set ℝ} (h : C.IsFullyDefinedOn J) : J ⊆ A := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (h i).trans (C.subset_ambient i)
/-- Full definition is preserved on smaller time sets. -/
theorem IsFullyDefinedOn.mono {C : Correspondence.{u, v} F A} {J K : Set ℝ}
    (h : C.IsFullyDefinedOn J) (hKJ : K ⊆ J) : C.IsFullyDefinedOn K :=
  fun i => hKJ.trans (h i)
/-- For a nonempty index family, full definition after time restriction means
original full definition and inclusion in the restricted time set. -/
theorem isFullyDefinedOn_restrictTime_iff [Nonempty ι]
    (C : Correspondence.{u, v} F A) (hBA : B ⊆ A) (J : Set ℝ) :
    (C.restrictTime hBA).IsFullyDefinedOn J ↔ C.IsFullyDefinedOn J ∧ J ⊆ B := by
  constructor
  · intro h
    refine ⟨fun i t ht => (h i ht).1, ?_⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact fun t ht => (h i ht).2
  · rintro ⟨hC, hJ⟩ i t ht
    exact ⟨hC i ht, hJ ht⟩
/-- Full definition is preserved by arbitrary reindexing. -/
theorem IsFullyDefinedOn.reindex {C : Correspondence.{u, v} F A} {J : Set ℝ}
    (h : C.IsFullyDefinedOn J) {κ : Type w'} (f : κ → ι) :
    (C.reindex f).IsFullyDefinedOn J := fun k => h (f k)
/-- Surjective reindexing preserves and reflects full definition. -/
theorem isFullyDefinedOn_reindex_iff (C : Correspondence.{u, v} F A) {κ : Type w'}
    (f : κ → ι) (hf : Function.Surjective f) (J : Set ℝ) :
    (C.reindex f).IsFullyDefinedOn J ↔ C.IsFullyDefinedOn J := by
  constructor
  · intro h i
    obtain ⟨k, rfl⟩ := hf i
    exact h k
  · exact fun h => h.reindex f
end Correspondence
end Bamler.MetricFlow
