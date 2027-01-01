/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceAmbientEmbedding
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMap
/-! # Exact comparison transport through ambient embeddings -/
open MeasureTheory ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v v' w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A} {D : Correspondence.{u, v'} F A}
namespace AmbientEmbedding
/-- Carry an actual common time through the embedding-domain inclusions. -/
abbrev commonTime (e : AmbientEmbedding C D) (i j : ι) (t : C.commonTimes i j) :
    D.commonTimes i j := ⟨t, e.times_subset i t.2.1, e.times_subset j t.2.2⟩
/-- Ambient embeddings preserve the exact cost between the actual backward kernel rows. -/
theorem kernelTransportCost_eq (e : AmbientEmbedding C D) (i j : ι)
    (s t : C.commonTimes i j) (hst : s ≤ t)
    (p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)) :
    D.kernelTransportCost i j (e.commonTime i j s) (e.commonTime i j t) hst p =
      C.kernelTransportCost i j s t hst p := by
  let a : A := ⟨s, C.subset_ambient i s.2.1⟩
  have h₁ : e.map a ∘ C.embedding i ⟨s, s.2.1⟩ =
      D.embedding i ⟨s, e.times_subset i s.2.1⟩ :=
    funext (e.map_embedding i ⟨s, s.2.1⟩)
  have h₂ : e.map a ∘ C.embedding j ⟨s, s.2.2⟩ =
      D.embedding j ⟨s, e.times_subset j s.2.2⟩ :=
    funext (e.map_embedding j ⟨s, s.2.2⟩)
  have h := wassersteinOnePrimal_map_comp_isometry
    ((F i).kernelProbability (C.leftTime i j s) (C.leftTime i j t) hst p.1)
    ((F j).kernelProbability (C.rightTime i j s) (C.rightTime i j t) hst p.2)
    (C.isometry_embedding i ⟨s, s.2.1⟩) (C.isometry_embedding j ⟨s, s.2.2⟩)
    (e.isometry_map a)
  rw [h₁, h₂] at h
  exact h
end AmbientEmbedding
variable {i j : ι} {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow}
  {J : Set ℝ} {r : ℝ}
/-- Move a comparison into the larger correspondence, retaining its exact exceptional set
and every original coupling at the same radius. -/
noncomputable def AdmissibleComparison.mapAmbient (B : C.AdmissibleComparison i j μ ν J r)
    (e : AmbientEmbedding C D) : D.AdmissibleComparison i j μ ν J r where
  positive := B.positive
  exceptional := B.exceptional
  measurable_exceptional := B.measurable_exceptional
  exceptional_subset := B.exceptional_subset
  retained := B.retained
  defined t ht := ⟨e.times_subset i (B.defined ht).1, e.times_subset j (B.defined ht).2⟩
  coupling := B.coupling
  isCoupling := B.isCoupling
  volume_le := B.volume_le
  kernel_cost_le s t hst := by
    calc
      _ = ∫⁻ p, C.kernelTransportCost i j (B.commonTime s) (B.commonTime t) hst p
          ∂B.coupling t := lintegral_congr
        (fun p => e.kernelTransportCost_eq i j (B.commonTime s) (B.commonTime t) hst p)
      _ ≤ _ := B.kernel_cost_le s t hst
/-- Moving a comparison retains its exact exceptional set. -/
@[simp] theorem AdmissibleComparison.mapAmbient_exceptional
    (B : C.AdmissibleComparison i j μ ν J r) (e : AmbientEmbedding C D) :
    (B.mapAmbient e).exceptional = B.exceptional := rfl
/-- Moving a comparison retains each actual coupling measure. -/
@[simp] theorem AdmissibleComparison.mapAmbient_coupling
    (B : C.AdmissibleComparison i j μ ν J r) (e : AmbientEmbedding C D)
    (t : (A \ B.exceptional : Set ℝ)) :
    (B.mapAmbient e).coupling t = B.coupling t := rfl
/-- When every target embedding time also exists in the source, pull back a comparison
with its exact exceptional set and couplings. Only ambient maps change. -/
noncomputable def AdmissibleComparison.comapAmbient (B : D.AdmissibleComparison i j μ ν J r)
    (e : AmbientEmbedding C D) (ht : ∀ k, D.times k ⊆ C.times k) :
    C.AdmissibleComparison i j μ ν J r where
  positive := B.positive
  exceptional := B.exceptional
  measurable_exceptional := B.measurable_exceptional
  exceptional_subset := B.exceptional_subset
  retained := B.retained
  defined t h := ⟨ht i (B.defined h).1, ht j (B.defined h).2⟩
  coupling := B.coupling
  isCoupling := B.isCoupling
  volume_le := B.volume_le
  kernel_cost_le s t hst := by
    let s' : C.commonTimes i j := ⟨s, ht i (B.defined s.2).1, ht j (B.defined s.2).2⟩
    let t' : C.commonTimes i j := ⟨t, ht i (B.defined t.2).1, ht j (B.defined t.2).2⟩
    calc
      _ = ∫⁻ p, D.kernelTransportCost i j (B.commonTime s) (B.commonTime t) hst p
          ∂B.coupling t := lintegral_congr
        (fun p => (e.kernelTransportCost_eq i j s' t' hst p).symm)
      _ ≤ _ := B.kernel_cost_le s t hst
/-- Pullback retains the exact exceptional time set. -/
@[simp] theorem AdmissibleComparison.comapAmbient_exceptional
    (B : D.AdmissibleComparison i j μ ν J r) (e : AmbientEmbedding C D)
    (ht : ∀ k, D.times k ⊆ C.times k) : (B.comapAmbient e ht).exceptional = B.exceptional := rfl
/-- Pullback retains each actual coupling measure. -/
@[simp] theorem AdmissibleComparison.comapAmbient_coupling
    (B : D.AdmissibleComparison i j μ ν J r) (e : AmbientEmbedding C D)
    (ht : ∀ k, D.times k ⊆ C.times k) (t : (A \ B.exceptional : Set ℝ)) :
    (B.comapAmbient e ht).coupling t = B.coupling t := rfl
/-- An ambient embedding can only decrease the within-correspondence distance. -/
theorem AmbientEmbedding.fDistanceWithin_le (e : AmbientEmbedding C D) :
    D.fDistanceWithin i j μ ν J ≤ C.fDistanceWithin i j μ ν J :=
  le_fDistanceWithin (fun _ B => fDistanceWithin_le_of_comparison (B.mapAmbient e))
/-- An ambient embedding with the same embedding time domains preserves the exact distance. -/
theorem AmbientEmbedding.fDistanceWithin_eq (e : AmbientEmbedding C D)
    (ht : ∀ k, D.times k ⊆ C.times k) :
    D.fDistanceWithin i j μ ν J = C.fDistanceWithin i j μ ν J :=
  le_antisymm e.fDistanceWithin_le
    (le_fDistanceWithin (fun _ B => fDistanceWithin_le_of_comparison (B.comapAmbient e ht)))
end Bamler.MetricFlow.Correspondence
