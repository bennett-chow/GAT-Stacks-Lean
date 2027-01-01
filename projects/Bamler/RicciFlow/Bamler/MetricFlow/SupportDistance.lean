/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportCorrespondence
import RicciFlow.MeasureTheory.Measure.CouplingPullback
/-! # F-distance is unchanged by restriction to source conjugate supports

The actual source-support inclusion pulls every admissible comparison back
and pushes it forward, preserving the exceptional set and kernel transport
integrals. The limit flow and all correspondence time sets stay unchanged.
Terminal support need not be the whole terminal slice.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
variable (C : Correspondence.{u, v} F A) (μ : ∀ k, (F (some k)).ConjugateHeatFlow)

private theorem supportCost (k : ℕ) (s t : C.commonTimes (some k) none) (hst : s ≤ t)
    (p : (μ k).restrictSupport.Slice (C.leftTime (some k) none t) ×
      (F none).Slice (C.rightTime (some k) none t)) :
    (C.restrictSourceSupport μ).kernelTransportCost (some k) none s t hst p =
      C.kernelTransportCost (some k) none s t hst (p.1.val,p.2) := by
  have he := restrictSourceSupport_map_kernelProbability C μ k ⟨s,s.2.1⟩
    (C.leftTime (some k) none t) hst p.1
  exact congrArg (fun q => wassersteinOnePrimal q
    (((F none).kernelProbability (C.rightTime (some k) none s)
      (C.rightTime (some k) none t) hst p.2).map
        (C.embedding none ⟨s,s.2.2⟩))) he

private def pullComparison (k : ℕ) (ν : (F none).ConjugateHeatFlow) {J : Set ℝ} {r : ℝ}
    (D : C.AdmissibleComparison (some k) none (μ k) ν J r) :
    (C.restrictSourceSupport μ).AdmissibleComparison (some k) none (μ k).onSupport ν J r := by
  classical
  have hp (t : (A \ D.exceptional : Set ℝ)) :
      ∃ q : Measure ((μ k).restrictSupport.Slice (C.leftTime (some k) none (D.commonTime t)) ×
          (F none).Slice (C.rightTime (some k) none (D.commonTime t))),
        q.IsCoupling ((μ k).onSupport.probability (C.leftTime (some k) none (D.commonTime t)))
          (ν.probability (C.rightTime (some k) none (D.commonTime t))) ∧
        q.map (Prod.map Subtype.val id) = D.coupling t := by
    apply exists_isCoupling_pullback
      ((μ k).onSupport.probability (C.leftTime (some k) none (D.commonTime t)))
      (ν.probability (C.rightTime (some k) none (D.commonTime t)))
      ((μ k).restrictSupport_measurableEmbedding _) MeasurableEmbedding.id
    have heμ : ((μ k).onSupport.probability (C.leftTime (some k) none (D.commonTime t))).map
        Subtype.val = (μ k).probability (C.leftTime (some k) none (D.commonTime t)) :=
      Subtype.ext ((μ k).map_onSupport_probability _)
    have heν : (ν.probability (C.rightTime (some k) none (D.commonTime t))).map id =
        ν.probability (C.rightTime (some k) none (D.commonTime t)) :=
      Subtype.ext ((ProbabilityMeasure.toMeasure_map _).trans Measure.map_id)
    rw [heμ, heν]
    exact D.isCoupling t
  choose q hq hmap using hp
  refine ⟨D.positive,D.exceptional,D.measurable_exceptional,D.exceptional_subset,
    D.retained,D.defined,q,hq,D.volume_le,?_⟩
  intro s t hst
  calc
    _ = ∫⁻ p, C.kernelTransportCost (some k) none (D.commonTime s) (D.commonTime t) hst
        (Prod.map Subtype.val id p) ∂q t := lintegral_congr (supportCost C μ k _ _ hst)
    _ = ∫⁻ p, C.kernelTransportCost (some k) none (D.commonTime s) (D.commonTime t) hst p
        ∂(q t).map (Prod.map Subtype.val id) :=
      (lintegral_map (C.measurable_kernelTransportCost _ _ _ _ hst)
        (((μ k).restrictSupport_measurableEmbedding _).measurable.prodMap measurable_id)).symm
    _ = _ := congrArg (fun q => ∫⁻ p, C.kernelTransportCost (some k) none
        (D.commonTime s) (D.commonTime t) hst p ∂q) (hmap t)
    _ ≤ _ := D.kernel_cost_le s t hst

private def pushComparison (k : ℕ) (ν : (F none).ConjugateHeatFlow) {J : Set ℝ} {r : ℝ}
    (D : (C.restrictSourceSupport μ).AdmissibleComparison (some k) none
      (μ k).onSupport ν J r) : C.AdmissibleComparison (some k) none (μ k) ν J r := by
  refine ⟨D.positive,D.exceptional,D.measurable_exceptional,D.exceptional_subset,
    D.retained,D.defined,(fun t => (D.coupling t).map (Prod.map Subtype.val id)),?_,D.volume_le,?_⟩
  · intro t
    have h := (D.isCoupling t).map
      ((μ k).restrictSupport_measurableEmbedding _).measurable measurable_id
    have heμ := (μ k).map_onSupport_probability
      (C.leftTime (some k) none (D.commonTime t))
    have heν := @Measure.map_id _ _
      (ν.probability (C.rightTime (some k) none (D.commonTime t)) :
        Measure ((F none).Slice (C.rightTime (some k) none (D.commonTime t))))
    exact (congrArg₂ (fun a b => ((D.coupling t).map (Prod.map Subtype.val id)).IsCoupling a b)
      heμ heν).mp h
  · intro s t hst
    calc
      _ = ∫⁻ p, C.kernelTransportCost (some k) none (D.commonTime s) (D.commonTime t) hst
          (Prod.map Subtype.val id p) ∂D.coupling t :=
        lintegral_map (C.measurable_kernelTransportCost (some k) none
          (D.commonTime s) (D.commonTime t) hst)
          (((μ k).restrictSupport_measurableEmbedding _).measurable.prodMap measurable_id)
      _ = _ := lintegral_congr (fun p => (supportCost C μ k _ _ hst p).symm)
      _ ≤ _ := D.kernel_cost_le s t hst

/-- Restricting source slices to their actual conjugate supports preserves
F-distance, for every retained time set and without terminal surjectivity. -/
theorem fDistanceWithin_restrictSourceSupport (k : ℕ) (ν : (F none).ConjugateHeatFlow) (J : Set ℝ) :
    (C.restrictSourceSupport μ).fDistanceWithin (some k) none (μ k).onSupport ν J =
      C.fDistanceWithin (some k) none (μ k) ν J := by
  apply le_antisymm
  · exact le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison (pullComparison C μ k ν D)
  · exact le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison (pushComparison C μ k ν D)
end Bamler.MetricFlow.Correspondence
