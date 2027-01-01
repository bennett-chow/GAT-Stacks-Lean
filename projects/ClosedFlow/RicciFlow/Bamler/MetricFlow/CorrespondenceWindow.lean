/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ComparisonAmbient
/-! # Time windows of correspondences and comparisons
Restrict actual comparisons to measurable time windows, restrict ambient
embeddings in time, and enlarge the ambient time set of a correspondence by
empty fibers. Couplings and kernel costs are the original ones throughout.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v v' w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B W J : Set ℝ}

/-- Restrict an actual ambient embedding to a smaller ambient time set. -/
def AmbientEmbedding.restrictTime {C : Correspondence.{u, v} F A}
    {D : Correspondence.{u, v'} F A} (e : AmbientEmbedding C D) (hBA : B ⊆ A) :
    AmbientEmbedding (C.restrictTime hBA) (D.restrictTime hBA) where
  times_subset i := inter_subset_inter_left _ (e.times_subset i)
  map t := e.map ⟨t, hBA t.2⟩
  isometry_map t := e.isometry_map ⟨t, hBA t.2⟩
  map_embedding i t x := e.map_embedding i ⟨t, t.2.1⟩ x

/-- The time-restricted embedding uses the original ambient maps. -/
@[simp] theorem AmbientEmbedding.restrictTime_map {C : Correspondence.{u, v} F A}
    {D : Correspondence.{u, v'} F A} (e : AmbientEmbedding C D) (hBA : B ⊆ A) (t : B) :
    (e.restrictTime hBA).map t = e.map ⟨t, hBA t.2⟩ := rfl

variable {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}

/-- Restrict an actual comparison to the part of the ambient time set inside a
measurable window. The exceptional set is exactly its intersection with the
window, the retained set is cut by the window, and every coupling is unchanged. -/
def AdmissibleComparison.restrictWindow (D : C.AdmissibleComparison i j μ ν J r)
    (hW : MeasurableSet W) :
    (C.restrictTime (inter_subset_left : A ∩ W ⊆ A)).AdmissibleComparison i j μ ν
      (J ∩ W) r where
  positive := D.positive
  exceptional := D.exceptional ∩ W
  measurable_exceptional := D.measurable_exceptional.inter hW.nullMeasurableSet
  exceptional_subset t ht := ⟨D.exceptional_subset ht.1, ht.2⟩
  retained t ht := ⟨⟨(D.retained ht.1).1, ht.2⟩, fun h => (D.retained ht.1).2 h.1⟩
  defined t ht := by
    have hgood : (t : ℝ) ∈ A \ D.exceptional := ⟨ht.1.1, fun he => ht.2 ⟨he, ht.1.2⟩⟩
    exact ⟨⟨(D.defined hgood).1, ht.1⟩, ⟨(D.defined hgood).2, ht.1⟩⟩
  coupling t := D.coupling ⟨t, t.2.1.1, fun he => t.2.2 ⟨he, t.2.1.2⟩⟩
  isCoupling t := D.isCoupling ⟨t, t.2.1.1, fun he => t.2.2 ⟨he, t.2.1.2⟩⟩
  volume_le := (measure_mono inter_subset_left).trans D.volume_le
  kernel_cost_le s t hst := D.kernel_cost_le
    ⟨s, s.2.1.1, fun he => s.2.2 ⟨he, s.2.1.2⟩⟩ ⟨t, t.2.1.1, fun he => t.2.2 ⟨he, t.2.1.2⟩⟩ hst

/-- Window restriction keeps exactly the window part of the exceptional set. -/
@[simp] theorem AdmissibleComparison.restrictWindow_exceptional
    (D : C.AdmissibleComparison i j μ ν J r) (hW : MeasurableSet W) :
    (D.restrictWindow hW).exceptional = D.exceptional ∩ W := rfl

/-- Window restriction keeps the actual coupling at every surviving time. -/
@[simp] theorem AdmissibleComparison.restrictWindow_coupling
    (D : C.AdmissibleComparison i j μ ν J r) (hW : MeasurableSet W)
    (t : ((A ∩ W) \ (D.exceptional ∩ W) : Set ℝ)) :
    (D.restrictWindow hW).coupling t =
      D.coupling ⟨t, t.2.1.1, fun he => t.2.2 ⟨he, t.2.1.2⟩⟩ := rfl

/-- The within-distance on a measurable window, retaining the window part of J,
is at most the original within-distance. -/
theorem fDistanceWithin_restrictWindow_le (hW : MeasurableSet W) :
    (C.restrictTime (inter_subset_left : A ∩ W ⊆ A)).fDistanceWithin i j μ ν (J ∩ W) ≤
      C.fDistanceWithin i j μ ν J :=
  le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison (D.restrictWindow hW)

private structure ExtensionFiber (C : Correspondence.{u, v} F A) (B : Set ℝ) (t : B) where
  Space : Type v
  metric : MetricSpace Space
  map : ∀ h : (t : ℝ) ∈ A, C.Space ⟨t, h⟩ → Space
  isometry_map : ∀ h, Isometry (map h)

attribute [instance] ExtensionFiber.metric

private def extensionFiber (C : Correspondence.{u, v} F A) (B : Set ℝ) (t : B) :
    ExtensionFiber C B t := by
  classical
  by_cases h : (t : ℝ) ∈ A
  · exact ⟨C.Space ⟨t, h⟩, inferInstance, fun _ => id, fun _ => isometry_id⟩
  · exact ⟨ULift.{v} Empty, inferInstance, fun h' => False.elim (h h'),
      fun h' => False.elim (h h')⟩

/-- Enlarge the ambient time set. Original fibers are kept at original ambient
times, new ambient times get empty fibers, and all embedding domains and point
maps are unchanged up to the identity of the original fibers. -/
def extendAmbient (C : Correspondence.{u, v} F A) (hAB : A ⊆ B) :
    Correspondence.{u, v} F B where
  Space t := (extensionFiber C B t).Space
  metric t := (extensionFiber C B t).metric
  times := C.times
  subset_domain := C.subset_domain
  subset_ambient i := (C.subset_ambient i).trans hAB
  embedding i t x := (extensionFiber C B ⟨t, hAB (C.subset_ambient i t.2)⟩).map
    (C.subset_ambient i t.2) (C.embedding i t x)
  isometry_embedding i t := ((extensionFiber C B ⟨t, hAB (C.subset_ambient i t.2)⟩).isometry_map
    (C.subset_ambient i t.2)).comp (C.isometry_embedding i t)

/-- The enlarged ambient slices are complete when the original ones are: the new ones are
empty. -/
instance extendAmbient_completeSpace (C : Correspondence.{u, v} F A) (hAB : A ⊆ B)
    [∀ t, CompleteSpace (C.Space t)] (t : B) : CompleteSpace ((C.extendAmbient hAB).Space t) := by
  change CompleteSpace (extensionFiber C B t).Space
  unfold extensionFiber
  by_cases h : (t : ℝ) ∈ A
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact inferInstanceAs (CompleteSpace (C.Space ⟨t, h⟩))
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact inferInstanceAs (CompleteSpace (ULift.{v} Empty))

/-- The enlarged ambient slices are separable when the original ones are: the new ones are
empty. -/
instance extendAmbient_separableSpace (C : Correspondence.{u, v} F A) (hAB : A ⊆ B)
    [∀ t, TopologicalSpace.SeparableSpace (C.Space t)] (t : B) :
    TopologicalSpace.SeparableSpace ((C.extendAmbient hAB).Space t) := by
  change TopologicalSpace.SeparableSpace (extensionFiber C B t).Space
  unfold extensionFiber
  by_cases h : (t : ℝ) ∈ A
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact inferInstanceAs (TopologicalSpace.SeparableSpace (C.Space ⟨t, h⟩))
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact inferInstanceAs (TopologicalSpace.SeparableSpace (ULift.{v} Empty))

/-- Ambient enlargement keeps every embedding domain exactly. -/
@[simp] theorem extendAmbient_times (C : Correspondence.{u, v} F A) (hAB : A ⊆ B) (i : ι) :
    (C.extendAmbient hAB).times i = C.times i := rfl

/-- Ambient enlargement does not change any backward-kernel transport cost. -/
theorem extendAmbient_kernelTransportCost (C : Correspondence.{u, v} F A) (hAB : A ⊆ B)
    (i j : ι) (s t : C.commonTimes i j) (hst : s ≤ t)
    (p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)) :
    (C.extendAmbient hAB).kernelTransportCost i j s t hst p =
      C.kernelTransportCost i j s t hst p :=
  wassersteinOnePrimal_map_comp_isometry _ _ (C.isometry_embedding i _)
    (C.isometry_embedding j _)
    ((extensionFiber C B ⟨s, hAB (C.subset_ambient i s.2.1)⟩).isometry_map
      (C.subset_ambient i s.2.1))

/-- Lift an actual comparison to a measurable window of the enlarged ambient
time set lying inside the original ambient time set. The exceptional set is
exactly the window part of the original one, with the same couplings. -/
def AdmissibleComparison.extendAmbientWindow (D : C.AdmissibleComparison i j μ ν J r)
    (hAB : A ⊆ B) (hW : MeasurableSet W) (hWA : W ⊆ A) :
    ((C.extendAmbient hAB).restrictTime (inter_subset_left : B ∩ W ⊆ B)).AdmissibleComparison
      i j μ ν (J ∩ W) r where
  positive := D.positive
  exceptional := D.exceptional ∩ W
  measurable_exceptional := D.measurable_exceptional.inter hW.nullMeasurableSet
  exceptional_subset t ht := ⟨hAB (D.exceptional_subset ht.1), ht.2⟩
  retained t ht := ⟨⟨hAB (D.retained ht.1).1, ht.2⟩, fun h => (D.retained ht.1).2 h.1⟩
  defined t ht := by
    have hgood : (t : ℝ) ∈ A \ D.exceptional := ⟨hWA ht.1.2, fun he => ht.2 ⟨he, ht.1.2⟩⟩
    exact ⟨⟨(D.defined hgood).1, ht.1⟩, ⟨(D.defined hgood).2, ht.1⟩⟩
  coupling t := D.coupling ⟨t, hWA t.2.1.2, fun he => t.2.2 ⟨he, t.2.1.2⟩⟩
  isCoupling t := D.isCoupling ⟨t, hWA t.2.1.2, fun he => t.2.2 ⟨he, t.2.1.2⟩⟩
  volume_le := (measure_mono inter_subset_left).trans D.volume_le
  kernel_cost_le s t hst := by
    let s' : (A \ D.exceptional : Set ℝ) := ⟨s, hWA s.2.1.2, fun he => s.2.2 ⟨he, s.2.1.2⟩⟩
    let t' : (A \ D.exceptional : Set ℝ) := ⟨t, hWA t.2.1.2, fun he => t.2.2 ⟨he, t.2.1.2⟩⟩
    calc _ = ∫⁻ p, C.kernelTransportCost i j (D.commonTime s') (D.commonTime t') hst p
          ∂D.coupling t' :=
        lintegral_congr fun p => C.extendAmbient_kernelTransportCost hAB i j
          (D.commonTime s') (D.commonTime t') hst p
      _ ≤ _ := D.kernel_cost_le s' t' hst

/-- The lifted window comparison keeps exactly the window part of the exceptional set. -/
@[simp] theorem AdmissibleComparison.extendAmbientWindow_exceptional
    (D : C.AdmissibleComparison i j μ ν J r) (hAB : A ⊆ B) (hW : MeasurableSet W)
    (hWA : W ⊆ A) : (D.extendAmbientWindow hAB hW hWA).exceptional = D.exceptional ∩ W := rfl

/-- On a measurable window inside the original ambient time set, the enlarged
correspondence has within-distance at most the original one. -/
theorem fDistanceWithin_extendAmbientWindow_le (hAB : A ⊆ B) (hW : MeasurableSet W)
    (hWA : W ⊆ A) :
    ((C.extendAmbient hAB).restrictTime (inter_subset_left : B ∩ W ⊆ B)).fDistanceWithin
      i j μ ν (J ∩ W) ≤ C.fDistanceWithin i j μ ν J :=
  le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison
    (D.extendAmbientWindow hAB hW hWA)
/-- Extend an actual comparison to an enlarged ambient time set that adds only a
null set of times. The exceptional set gains exactly the added times; the radius,
retained set and couplings are unchanged. -/
def AdmissibleComparison.extendAmbientConull (D : C.AdmissibleComparison i j μ ν J r)
    (hAB : A ⊆ B) (hnull : volume (B \ A) = 0) :
    (C.extendAmbient hAB).AdmissibleComparison i j μ ν J r where
  positive := D.positive
  exceptional := D.exceptional ∪ (B \ A)
  measurable_exceptional := D.measurable_exceptional.union (NullMeasurableSet.of_null hnull)
  exceptional_subset := union_subset (D.exceptional_subset.trans hAB) sdiff_subset
  retained t ht := ⟨hAB (D.retained ht).1, fun h => h.elim (D.retained ht).2
    (fun h' => h'.2 (D.retained ht).1)⟩
  defined t ht := by
    have hA : (t : ℝ) ∈ A := by_contra fun h => ht.2 (Or.inr ⟨ht.1, h⟩)
    exact D.defined ⟨hA, fun he => ht.2 (Or.inl he)⟩
  coupling t := D.coupling ⟨t, by_contra fun h => t.2.2 (Or.inr ⟨t.2.1, h⟩),
    fun he => t.2.2 (Or.inl he)⟩
  isCoupling t := D.isCoupling ⟨t, by_contra fun h => t.2.2 (Or.inr ⟨t.2.1, h⟩),
    fun he => t.2.2 (Or.inl he)⟩
  volume_le := (measure_union_le _ _).trans (by rw [hnull, add_zero]; exact D.volume_le)
  kernel_cost_le s t hst := by
    let s' : (A \ D.exceptional : Set ℝ) := ⟨s, by_contra fun h => s.2.2 (Or.inr ⟨s.2.1, h⟩),
      fun he => s.2.2 (Or.inl he)⟩
    let t' : (A \ D.exceptional : Set ℝ) := ⟨t, by_contra fun h => t.2.2 (Or.inr ⟨t.2.1, h⟩),
      fun he => t.2.2 (Or.inl he)⟩
    calc _ = ∫⁻ p, C.kernelTransportCost i j (D.commonTime s') (D.commonTime t') hst p
          ∂D.coupling t' :=
        lintegral_congr fun p => C.extendAmbient_kernelTransportCost hAB i j
          (D.commonTime s') (D.commonTime t') hst p
      _ ≤ _ := D.kernel_cost_le s' t' hst

/-- A null ambient enlargement does not increase the within-distance. -/
theorem fDistanceWithin_extendAmbient_le (hAB : A ⊆ B) (hnull : volume (B \ A) = 0) :
    (C.extendAmbient hAB).fDistanceWithin i j μ ν J ≤ C.fDistanceWithin i j μ ν J :=
  le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison
    (D.extendAmbientConull hAB hnull)
end Bamler.MetricFlow.Correspondence
