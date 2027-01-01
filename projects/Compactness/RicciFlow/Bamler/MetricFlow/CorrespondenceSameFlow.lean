/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceSliceBounds
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.MeasureTheory.WassersteinOne.OptimalCoupling
/-! # Distance between conjugate flows in a common embedded metric flow
Journal Lemma 5.14, allowing different source time restrictions. Slice transport
bounds produce actual optimal terminal couplings controlling every earlier time.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I A : Set ℝ} (F : MetricFlow.{u} I)
  {S : ι → Set ℝ} (hS : ∀ i, S i ⊆ I)
  (C : Correspondence.{u, v} (fun i => F.restrict (hS i)) A) (i j : ι)

/-- Matching embeddings identify the ambient backward-kernel cost with the
source cost, which contracts the distance between the terminal points. -/
theorem kernelTransportCost_le_of_same_embeddings
    (hC : ∀ (s : C.commonTimes i j) (x : F.Slice ⟨s, hS i (C.subset_domain i s.2.1)⟩),
      C.embedding i ⟨s, s.2.1⟩ x = C.embedding j ⟨s, s.2.2⟩ x)
    (s t : C.commonTimes i j) (hst : s ≤ t)
    (p : (F.restrict (hS i)).Slice (C.leftTime i j t) ×
      (F.restrict (hS j)).Slice (C.rightTime i j t)) :
    C.kernelTransportCost i j s t hst p ≤ edist p.1 p.2 := by
  let a := C.embedding i ⟨s, s.2.1⟩
  have hb : C.embedding j ⟨s, s.2.2⟩ = a := funext fun x => (hC s x).symm
  let μ : ProbabilityMeasure (F.Slice ⟨s, hS i (C.subset_domain i s.2.1)⟩) :=
    F.kernelProbability ⟨s, hS i (C.subset_domain i s.2.1)⟩
      ⟨t, hS i (C.subset_domain i t.2.1)⟩ hst p.1
  let ν : ProbabilityMeasure (F.Slice ⟨s, hS i (C.subset_domain i s.2.1)⟩) :=
    F.kernelProbability ⟨s, hS i (C.subset_domain i s.2.1)⟩
      ⟨t, hS i (C.subset_domain i t.2.1)⟩ hst p.2
  change wassersteinOnePrimal (μ.map a) (ν.map (C.embedding j ⟨s, s.2.2⟩)) ≤ _
  exact ((congrArg (fun b => wassersteinOnePrimal (μ.map a) (ν.map b)) hb).trans
    (wassersteinOnePrimal_map_eq_of_complete_source μ ν (C.isometry_embedding i _))).trans_le
      (F.wassersteinOnePrimal_kernel_le_edist _ _ hst _ _)

/-- Construct an actual comparison with the prescribed exceptional set from
slice transport bounds. One optimal coupling at each terminal time controls
all earlier good times by kernel contraction. -/
noncomputable def comparisonOfSameEmbeddings
    (hC : ∀ (s : C.commonTimes i j) (x : F.Slice ⟨s, hS i (C.subset_domain i s.2.1)⟩),
      C.embedding i ⟨s, s.2.1⟩ x = C.embedding j ⟨s, s.2.2⟩ x)
    (μ : (F.restrict (hS i)).ConjugateHeatFlow)
    (ν : (F.restrict (hS j)).ConjugateHeatFlow) {J : Set ℝ} {r : ℝ} (hr : 0 < r)
    (E : Set ℝ) (hEm : NullMeasurableSet E volume) (hEA : E ⊆ A)
    (hJ : J ⊆ A \ E) (hE : A \ E ⊆ C.commonTimes i j)
    (hvol : volume E ≤ ENNReal.ofReal (r ^ 2))
    (hb : ∀ t : (A \ E : Set ℝ),
      wassersteinOnePrimal (μ.probability (C.leftTime i j ⟨t, hE t.2⟩))
        (ν.probability (C.rightTime i j ⟨t, hE t.2⟩)) ≤ ENNReal.ofReal r) :
    C.AdmissibleComparison i j μ ν J r := by
  choose q hq hcost using fun t : (A \ E : Set ℝ) =>
    exists_isCoupling_lintegral_edist_eq
      (μ.probability (C.leftTime i j ⟨t, hE t.2⟩))
      (ν.probability (C.rightTime i j ⟨t, hE t.2⟩))
  exact {
    positive := hr
    exceptional := E
    measurable_exceptional := hEm
    exceptional_subset := hEA
    retained := hJ
    defined := hE
    coupling := q
    isCoupling := hq
    volume_le := hvol
    kernel_cost_le := fun s t hst =>
      (lintegral_mono (fun p => C.kernelTransportCost_le_of_same_embeddings F hS i j hC
        ⟨s, hE s.2⟩ ⟨t, hE t.2⟩ hst p)).trans ((hcost t).trans_le (hb t)) }

/-- Each actual comparison bounds transport of the original slice probabilities
when the two correspondence embeddings agree. -/
theorem wassersteinOnePrimal_le_of_same_embeddings
    (hC : ∀ (s : C.commonTimes i j) (x : F.Slice ⟨s, hS i (C.subset_domain i s.2.1)⟩),
      C.embedding i ⟨s, s.2.1⟩ x = C.embedding j ⟨s, s.2.2⟩ x)
    {μ : (F.restrict (hS i)).ConjugateHeatFlow}
    {ν : (F.restrict (hS j)).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison i j μ ν J r) (t : (A \ B.exceptional : Set ℝ)) :
    wassersteinOnePrimal (μ.probability (C.leftTime i j (B.commonTime t)))
      (ν.probability (C.rightTime i j (B.commonTime t))) ≤ ENNReal.ofReal r := by
  let a := C.embedding i ⟨t, (B.defined t.2).1⟩
  have hb : C.embedding j ⟨t, (B.defined t.2).2⟩ = a :=
    funext fun x => (hC (B.commonTime t) x).symm
  let μt : ProbabilityMeasure (F.Slice ⟨t, hS i (C.subset_domain i (B.defined t.2).1)⟩) :=
    μ.probability (C.leftTime i j (B.commonTime t))
  let νt : ProbabilityMeasure (F.Slice ⟨t, hS i (C.subset_domain i (B.defined t.2).1)⟩) :=
    ν.probability (C.rightTime i j (B.commonTime t))
  have heq : wassersteinOnePrimal (μt.map a)
      (νt.map (C.embedding j ⟨t, (B.defined t.2).2⟩)) = wassersteinOnePrimal μt νt :=
    ((congrArg (fun b => wassersteinOnePrimal (μt.map a) (νt.map b)) hb).trans
      (wassersteinOnePrimal_map_eq_of_complete_source μt νt (C.isometry_embedding i _)))
  exact heq.symm.trans_le (B.wassersteinOnePrimal_le t)

/-- At a fixed radius, actual comparison data exist exactly when the exceptional
set and same-source slice transport bounds exist. -/
theorem nonempty_admissibleComparison_iff_of_same_embeddings
    (hC : ∀ (s : C.commonTimes i j) (x : F.Slice ⟨s, hS i (C.subset_domain i s.2.1)⟩),
      C.embedding i ⟨s, s.2.1⟩ x = C.embedding j ⟨s, s.2.2⟩ x)
    (μ : (F.restrict (hS i)).ConjugateHeatFlow)
    (ν : (F.restrict (hS j)).ConjugateHeatFlow) (J : Set ℝ) (r : ℝ) :
    Nonempty (C.AdmissibleComparison i j μ ν J r) ↔
      0 < r ∧ ∃ (E : Set ℝ) (hE : A \ E ⊆ C.commonTimes i j),
        NullMeasurableSet E volume ∧ E ⊆ A ∧ J ⊆ A \ E ∧
        volume E ≤ ENNReal.ofReal (r ^ 2) ∧
        ∀ t : (A \ E : Set ℝ),
          wassersteinOnePrimal (μ.probability (C.leftTime i j ⟨t, hE t.2⟩))
            (ν.probability (C.rightTime i j ⟨t, hE t.2⟩)) ≤ ENNReal.ofReal r := by
  constructor
  · rintro ⟨B⟩
    exact ⟨B.positive, B.exceptional, B.defined, B.measurable_exceptional,
      B.exceptional_subset, B.retained, B.volume_le,
      C.wassersteinOnePrimal_le_of_same_embeddings F hS i j hC B⟩
  · rintro ⟨hr, E, hE, hEm, hEA, hJ, hvol, hb⟩
    exact ⟨C.comparisonOfSameEmbeddings F hS i j hC μ ν hr E hEm hEA hJ hE hvol hb⟩

/-- Journal Lemma 5.14: the within-correspondence distance for two conjugate
flows on the same embedded metric flow is the infimum of positive radii
controlling the exceptional volume and each remaining slice transport. -/
theorem fDistanceWithin_eq_of_same_embeddings
    (hC : ∀ (s : C.commonTimes i j) (x : F.Slice ⟨s, hS i (C.subset_domain i s.2.1)⟩),
      C.embedding i ⟨s, s.2.1⟩ x = C.embedding j ⟨s, s.2.2⟩ x)
    (μ : (F.restrict (hS i)).ConjugateHeatFlow)
    (ν : (F.restrict (hS j)).ConjugateHeatFlow) (J : Set ℝ) :
    C.fDistanceWithin i j μ ν J =
      ⨅ (r : ℝ) (_ : 0 < r ∧ ∃ (E : Set ℝ) (hE : A \ E ⊆ C.commonTimes i j),
        NullMeasurableSet E volume ∧ E ⊆ A ∧ J ⊆ A \ E ∧
        volume E ≤ ENNReal.ofReal (r ^ 2) ∧
        ∀ t : (A \ E : Set ℝ),
          wassersteinOnePrimal (μ.probability (C.leftTime i j ⟨t, hE t.2⟩))
            (ν.probability (C.rightTime i j ⟨t, hE t.2⟩)) ≤ ENNReal.ofReal r),
        ENNReal.ofReal r := by
  apply iInf_congr
  intro r
  rw [C.nonempty_admissibleComparison_iff_of_same_embeddings F hS i j hC μ ν J r]
end Bamler.MetricFlow.Correspondence
