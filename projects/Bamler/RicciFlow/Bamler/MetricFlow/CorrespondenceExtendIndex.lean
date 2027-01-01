/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.PartialStarAmalgamation
import RicciFlow.Bamler.MetricFlow.CorrespondenceAmbientEmbedding
/-! # Extend one embedding domain without changing any actual flow -/
open Set Function TopologicalSpace MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u w
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}

private structure ExtensionBase (C : Correspondence.{u, u} F A) (k : ι) (t : A) where
  Space : Type u
  metric : MetricSpace Space
  separable : SeparableSpace Space
  ofSlice : ∀ h : (t : ℝ) ∈ I k, (F k).Slice ⟨t, h⟩ → Space
  isometry_ofSlice : ∀ h, Isometry (ofSlice h)
  old : (t : ℝ) ∈ C.times k → Space → C.Space t
  isometry_old : ∀ h, Isometry (old h)
  commute : ∀ (h : (t : ℝ) ∈ C.times k) (x : (F k).Slice ⟨t, C.subset_domain k h⟩),
    old h (ofSlice (C.subset_domain k h) x) = C.embedding k ⟨t, h⟩ x
attribute [instance] ExtensionBase.metric ExtensionBase.separable

private theorem nonemptyExtensionBase (C : Correspondence.{u, u} F A) (k : ι) (t : A) :
    Nonempty (ExtensionBase C k t) := by
  classical
  by_cases ht : (t : ℝ) ∈ I k
  · exact ⟨⟨(F k).Slice ⟨t, ht⟩, inferInstance, inferInstance,
      fun _ => id, fun _ => isometry_id,
      fun h => C.embedding k ⟨t, h⟩, fun h => C.isometry_embedding k ⟨t, h⟩,
      fun _ _ => rfl⟩⟩
  · exact ⟨⟨ULift.{u} Empty, inferInstance, inferInstance,
      fun h => False.elim (ht h), fun h => False.elim (ht h),
      fun _ x => Empty.elim x.down, fun _ x => Empty.elim x.down,
      fun h => False.elim (ht (C.subset_domain k h))⟩⟩

private noncomputable def extensionBase (C : Correspondence.{u, u} F A) (k : ι) (t : A) :
    ExtensionBase C k t := Classical.choice (nonemptyExtensionBase C k t)

private structure ExtensionFiber (C : Correspondence.{u, u} F A) (k : ι) (t : A) where
  Space : Type u
  metric : MetricSpace Space
  complete : CompleteSpace Space
  separable : SeparableSpace Space
  map : C.Space t → Space
  isometry_map : Isometry map
  base : ∀ h : (t : ℝ) ∈ I k, (F k).Slice ⟨t, h⟩ → Space
  isometry_base : ∀ h, Isometry (base h)
  commute : ∀ (h : (t : ℝ) ∈ C.times k) (x : (F k).Slice ⟨t, C.subset_domain k h⟩),
    map (C.embedding k ⟨t, h⟩ x) = base (C.subset_domain k h) x
attribute [instance] ExtensionFiber.metric ExtensionFiber.complete ExtensionFiber.separable

private theorem nonemptyExtensionFiber (C : Correspondence.{u, u} F A)
    [∀ t, SeparableSpace (C.Space t)] (k : ι) (t : A) : Nonempty (ExtensionFiber C k t) := by
  classical
  let B := extensionBase C k t
  obtain ⟨Z, mz, cz, sz, i, j, hi, hj, hcomm⟩ :=
    Metric.exists_complete_separable_extension_with_base (C.Space t) B.Space
      ((t : ℝ) ∈ C.times k) B.old B.isometry_old
  refine ⟨⟨Z, mz, cz, sz, i, hi, fun h => j ∘ B.ofSlice h,
    fun h => hj.comp (B.isometry_ofSlice h), ?_⟩⟩
  intro h x
  have hh := congrFun (hcomm h) (B.ofSlice (C.subset_domain k h) x)
  simpa only [Function.comp_apply, B.commute h x] using hh

private noncomputable def extensionFiber (C : Correspondence.{u, u} F A)
    [∀ t, SeparableSpace (C.Space t)] (k : ι) (t : A) : ExtensionFiber C k t :=
  Classical.choice (nonemptyExtensionFiber C k t)

private noncomputable def extensionTimes (C : Correspondence.{u, u} F A) (k i : ι) : Set ℝ :=
  by
    classical
    exact if i = k then I i ∩ A else C.times i

private theorem extensionSubsetDomain (C : Correspondence.{u, u} F A) (k i : ι) :
    extensionTimes C k i ⊆ I i := by
  classical
  by_cases h : i = k
  · simp only [extensionTimes, ite_eq_left h]
    exact inter_subset_left
  · simp only [extensionTimes, ite_eq_right h]
    exact C.subset_domain i

private theorem extensionSubsetAmbient (C : Correspondence.{u, u} F A) (k i : ι) :
    extensionTimes C k i ⊆ A := by
  classical
  by_cases h : i = k
  · simp only [extensionTimes, ite_eq_left h]
    exact inter_subset_right
  · simp only [extensionTimes, ite_eq_right h]
    exact C.subset_ambient i

private noncomputable def extensionEmbedding (C : Correspondence.{u, u} F A)
    [∀ t, SeparableSpace (C.Space t)] (k i : ι) (t : extensionTimes C k i) :
    (F i).Slice ⟨t, extensionSubsetDomain C k i t.property⟩ →
      (extensionFiber C k ⟨t, extensionSubsetAmbient C k i t.property⟩).Space := by
  classical
  by_cases h : i = k
  · subst i
    have ht : (t : ℝ) ∈ I k ∩ A := by simpa [extensionTimes] using t.property
    exact (extensionFiber C k ⟨t, ht.2⟩).base ht.1
  · have ht : (t : ℝ) ∈ C.times i := by simpa only [extensionTimes, ite_eq_right h] using t.property
    exact (extensionFiber C k _).map ∘ C.embedding i ⟨t, ht⟩

private theorem extensionEmbedding_isometry (C : Correspondence.{u, u} F A)
    [∀ t, SeparableSpace (C.Space t)] (k i : ι) (t : extensionTimes C k i) :
    Isometry (extensionEmbedding C k i t) := by
  classical
  by_cases h : i = k
  · subst i
    simp only [extensionEmbedding]
    exact (extensionFiber C k _).isometry_base _
  · simp only [extensionEmbedding, dite_eq_right h]
    exact (extensionFiber C k _).isometry_map.comp (C.isometry_embedding i _)

private noncomputable def extendIndex (C : Correspondence.{u, u} F A)
    [∀ t, SeparableSpace (C.Space t)] (k : ι) : Correspondence.{u, u} F A where
  Space t := (extensionFiber C k t).Space
  metric t := (extensionFiber C k t).metric
  times := extensionTimes C k
  subset_domain := extensionSubsetDomain C k
  subset_ambient := extensionSubsetAmbient C k
  embedding := extensionEmbedding C k
  isometry_embedding := extensionEmbedding_isometry C k

private noncomputable def extensionAmbientEmbedding (C : Correspondence.{u, u} F A)
    [∀ t, SeparableSpace (C.Space t)] (k : ι) : AmbientEmbedding C (extendIndex C k) where
  times_subset i := by
    classical
    by_cases h : i = k
    · simpa only [extendIndex, extensionTimes, ite_eq_left h] using
        (subset_inter (C.subset_domain i) (C.subset_ambient i))
    · simpa only [extendIndex, extensionTimes, ite_eq_right h] using
        (subset_rfl : C.times i ⊆ C.times i)
  map t := (extensionFiber C k t).map
  isometry_map t := (extensionFiber C k t).isometry_map
  map_embedding i t x := by
    classical
    by_cases h : i = k
    · subst i
      change _ = extensionEmbedding C k k ⟨t, by
        simp only [extensionTimes, ite_true]
        exact ⟨C.subset_domain k t.property, C.subset_ambient k t.property⟩⟩ x
      simp only [extensionEmbedding]
      exact (extensionFiber C k ⟨t, C.subset_ambient k t.property⟩).commute t.property x
    · change _ = extensionEmbedding C k i ⟨t, by
        simpa only [extensionTimes, ite_eq_right h] using t.property⟩ x
      simp only [extensionEmbedding, dite_eq_right h]
      rfl

/-- Extend one indexed flow's embedding domain to ALL its actual times in
the ambient domain. Other embedding domains are unchanged. The new ambient
slices are complete and separable, and an ACTUAL isometric ambient map commutes
with every original source embedding. The original ambient slices need only
be separable; the actual flows and kernels are never modified. -/
theorem exists_complete_separable_extend_index (C : Correspondence.{u, u} F A)
    [∀ t, SeparableSpace (C.Space t)] (k : ι) :
    ∃ D : Correspondence.{u, u} F A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      D.times k = I k ∩ A ∧ (∀ i, i ≠ k → D.times i = C.times i) ∧
      Nonempty (AmbientEmbedding C D) := by
  classical
  refine ⟨extendIndex C k, fun t => (extensionFiber C k t).complete,
    fun t => (extensionFiber C k t).separable, ?_, ?_, ⟨extensionAmbientEmbedding C k⟩⟩
  · simp [extendIndex, extensionTimes]
  · intro i hi
    simp only [extendIndex, extensionTimes, ite_eq_right hi]
end Bamler.MetricFlow.Correspondence
