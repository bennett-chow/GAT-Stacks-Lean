/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
/-! # Correspondences of past restrictions
Restrict every flow of a correspondence and its ambient time set to the times not after a
fixed time. The ambient slices and embeddings are the original ones. Every actual comparison
restricts with its original couplings, so the within-distance of the restricted conjugate heat
flows, retaining the past part of the designated times, is at most the original one.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}

/-- The correspondence of the restrictions of all flows to the times not after `T`, over the
ambient times not after `T`, with the original ambient slices and embeddings. -/
def past (C : Correspondence.{u, v} F A) (T : ℝ) :
    Correspondence.{u, v}
      (fun k => (F k).restrict (inter_subset_left : I k ∩ Iic T ⊆ I k)) (A ∩ Iic T) where
  Space t := C.Space ⟨t, t.2.1⟩
  metric _ := C.metric _
  times k := C.times k ∩ Iic T
  subset_domain k _ h := ⟨C.subset_domain k h.1, h.2⟩
  subset_ambient k _ h := ⟨C.subset_ambient k h.1, h.2⟩
  embedding k t x := C.embedding k ⟨t, t.2.1⟩ x
  isometry_embedding k t := C.isometry_embedding k ⟨t, t.2.1⟩

@[simp] theorem past_times (C : Correspondence.{u, v} F A) (T : ℝ) (k : ι) :
    (C.past T).times k = C.times k ∩ Iic T := rfl

/-- The past correspondence uses the original embeddings. -/
theorem past_embedding (C : Correspondence.{u, v} F A) (T : ℝ) (k : ι)
    (t : (C.past T).times k) :
    (C.past T).embedding k t = C.embedding k ⟨t, t.2.1⟩ := rfl

variable {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}

/-- Restrict an actual comparison to the past of `T`. The exceptional set is exactly its part
not after `T`, the retained set is cut at `T`, and every coupling is unchanged. -/
def AdmissibleComparison.past (D : C.AdmissibleComparison i j μ ν J r) (T : ℝ) :
    (C.past T).AdmissibleComparison i j (μ.restrict (F i) inter_subset_left)
      (ν.restrict (F j) inter_subset_left) (J ∩ Iic T) r where
  positive := D.positive
  exceptional := D.exceptional ∩ Iic T
  measurable_exceptional := D.measurable_exceptional.inter measurableSet_Iic.nullMeasurableSet
  exceptional_subset t ht := ⟨D.exceptional_subset ht.1, ht.2⟩
  retained t ht := ⟨⟨(D.retained ht.1).1, ht.2⟩, fun h => (D.retained ht.1).2 h.1⟩
  defined t ht := by
    have hgood : (t : ℝ) ∈ A \ D.exceptional := ⟨ht.1.1, fun he => ht.2 ⟨he, ht.1.2⟩⟩
    exact ⟨⟨(D.defined hgood).1, ht.1.2⟩, ⟨(D.defined hgood).2, ht.1.2⟩⟩
  coupling t := D.coupling ⟨t, t.2.1.1, fun he => t.2.2 ⟨he, t.2.1.2⟩⟩
  isCoupling t := D.isCoupling ⟨t, t.2.1.1, fun he => t.2.2 ⟨he, t.2.1.2⟩⟩
  volume_le := (measure_mono inter_subset_left).trans D.volume_le
  kernel_cost_le s t hst := D.kernel_cost_le
    ⟨s, s.2.1.1, fun he => s.2.2 ⟨he, s.2.1.2⟩⟩ ⟨t, t.2.1.1, fun he => t.2.2 ⟨he, t.2.1.2⟩⟩ hst

/-- Past restriction keeps exactly the past part of the exceptional set. -/
@[simp] theorem AdmissibleComparison.past_exceptional
    (D : C.AdmissibleComparison i j μ ν J r) (T : ℝ) :
    (D.past T).exceptional = D.exceptional ∩ Iic T := rfl

/-- The within-distance of the past restrictions, retaining the past part of `J`, is at most
the original within-distance. -/
theorem fDistanceWithin_past_le (T : ℝ) :
    (C.past T).fDistanceWithin i j (μ.restrict (F i) inter_subset_left)
        (ν.restrict (F j) inter_subset_left) (J ∩ Iic T) ≤
      C.fDistanceWithin i j μ ν J :=
  le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison (D.past T)
end Bamler.MetricFlow.Correspondence
