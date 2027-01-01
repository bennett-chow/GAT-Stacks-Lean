/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceFlowIsometry
import RicciFlow.MeasureTheory.Measure.CouplingMap
import RicciFlow.MeasureTheory.Measure.ProbabilityMap

/-! # Radiuswise comparison transport along flow isometries

Transporting a correspondence along slice-wise flow isometries preserves the
existence of admissible comparisons at each fixed real radius and retained
time set. The proof pushes every coupling through the two slice isometries in
one direction and through their inverses in the other.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal

universe u v w

namespace Bamler.MetricFlow.Correspondence

private theorem transportFlowIsometry_kernelTransportCost
    {ι : Type w} {I : ι → Set ℝ} {F G : ∀ i, MetricFlow.{u} (I i)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ i, FlowIsometry (G i) (F i)) (i j : ι)
    (s t : C.commonTimes i j) (hst : s ≤ t)
    (p : (G i).Slice (C.leftTime i j t) ×
      (G j).Slice (C.rightTime i j t)) :
    (C.transportFlowIsometry e).kernelTransportCost i j s t hst p =
      C.kernelTransportCost i j s t hst
        ((e i).slice (C.leftTime i j t) p.1,
          (e j).slice (C.rightTime i j t) p.2) := by
  change wassersteinOnePrimal
      (((G i).kernelProbability (C.leftTime i j s) (C.leftTime i j t) hst p.1).map
        (C.embedding i ⟨s, s.2.1⟩ ∘ (e i).slice (C.leftTime i j s)))
      (((G j).kernelProbability (C.rightTime i j s) (C.rightTime i j t) hst p.2).map
        (C.embedding j ⟨s, s.2.2⟩ ∘ (e j).slice (C.rightTime i j s))) =
    wassersteinOnePrimal
      (((F i).kernelProbability (C.leftTime i j s) (C.leftTime i j t) hst
        ((e i).slice (C.leftTime i j t) p.1)).map
          (C.embedding i ⟨s, s.2.1⟩))
      (((F j).kernelProbability (C.rightTime i j s) (C.rightTime i j t) hst
        ((e j).slice (C.rightTime i j t) p.2)).map
          (C.embedding j ⟨s, s.2.2⟩))
  apply congrArg₂ wassersteinOnePrimal
  · calc
      _ = (((G i).kernelProbability (C.leftTime i j s) (C.leftTime i j t) hst
          p.1).map ((e i).slice (C.leftTime i j s))).map
            (C.embedding i ⟨s, s.2.1⟩) :=
        (ProbabilityMeasure.map_map _ (C.measurable_embedding i ⟨s, s.2.1⟩)
          ((e i).measurable_slice (C.leftTime i j s))).symm
      _ = _ := congrArg (fun q => q.map (C.embedding i ⟨s, s.2.1⟩))
        ((e i).map_kernelProbability (C.leftTime i j s) (C.leftTime i j t) hst p.1)
  · calc
      _ = (((G j).kernelProbability (C.rightTime i j s) (C.rightTime i j t) hst
          p.2).map ((e j).slice (C.rightTime i j s))).map
            (C.embedding j ⟨s, s.2.2⟩) :=
        (ProbabilityMeasure.map_map _ (C.measurable_embedding j ⟨s, s.2.2⟩)
          ((e j).measurable_slice (C.rightTime i j s))).symm
      _ = _ := congrArg (fun q => q.map (C.embedding j ⟨s, s.2.2⟩))
        ((e j).map_kernelProbability (C.rightTime i j s) (C.rightTime i j t) hst p.2)

private def pushComparison
    {ι : Type w} {I : ι → Set ℝ} {F G : ∀ i, MetricFlow.{u} (I i)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ i, FlowIsometry (G i) (F i)) (i j : ι)
    (μ : (G i).ConjugateHeatFlow) (ν : (G j).ConjugateHeatFlow)
    {J : Set ℝ} {r : ℝ}
    (D : (C.transportFlowIsometry e).AdmissibleComparison i j μ ν J r) :
    C.AdmissibleComparison i j ((e i).mapConjugateHeatFlow μ)
      ((e j).mapConjugateHeatFlow ν) J r := by
  let f (t : (A \ D.exceptional : Set ℝ)) :=
    Prod.map
      ((e i).slice ((C.transportFlowIsometry e).leftTime i j (D.commonTime t)))
      ((e j).slice ((C.transportFlowIsometry e).rightTime i j (D.commonTime t)))
  have hf (t : (A \ D.exceptional : Set ℝ)) : Measurable (f t) :=
    ((e i).measurable_slice _).prodMap ((e j).measurable_slice _)
  refine ⟨D.positive, D.exceptional, D.measurable_exceptional,
    D.exceptional_subset, D.retained, D.defined,
    (fun t => (D.coupling t).map (f t)), ?_, D.volume_le, ?_⟩
  · intro t
    have h := (D.isCoupling t).map
      ((e i).measurable_slice _) ((e j).measurable_slice _)
    simpa only [FlowIsometry.mapConjugateHeatFlow_probability] using h
  · intro s t hst
    calc
      _ = ∫⁻ p, C.kernelTransportCost i j (D.commonTime s) (D.commonTime t) hst
          (f t p) ∂D.coupling t :=
        lintegral_map
          (C.measurable_kernelTransportCost i j (D.commonTime s) (D.commonTime t) hst)
          (hf t)
      _ = ∫⁻ p, (C.transportFlowIsometry e).kernelTransportCost i j
          (D.commonTime s) (D.commonTime t) hst p ∂D.coupling t :=
        lintegral_congr (fun p =>
          (transportFlowIsometry_kernelTransportCost C e i j
            (D.commonTime s) (D.commonTime t) hst p).symm)
      _ ≤ _ := D.kernel_cost_le s t hst

private def pullComparison
    {ι : Type w} {I : ι → Set ℝ} {F G : ∀ i, MetricFlow.{u} (I i)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ i, FlowIsometry (G i) (F i)) (i j : ι)
    (μ : (G i).ConjugateHeatFlow) (ν : (G j).ConjugateHeatFlow)
    {J : Set ℝ} {r : ℝ}
    (D : C.AdmissibleComparison i j ((e i).mapConjugateHeatFlow μ)
      ((e j).mapConjugateHeatFlow ν) J r) :
    (C.transportFlowIsometry e).AdmissibleComparison i j μ ν J r := by
  let f (t : (A \ D.exceptional : Set ℝ)) :=
    Prod.map
      ((e i).slice (C.leftTime i j (D.commonTime t))).symm
      ((e j).slice (C.rightTime i j (D.commonTime t))).symm
  have hf (t : (A \ D.exceptional : Set ℝ)) : Measurable (f t) :=
    ((e i).slice _).symm.continuous.measurable.prodMap
      ((e j).slice _).symm.continuous.measurable
  refine ⟨D.positive, D.exceptional, D.measurable_exceptional,
    D.exceptional_subset, D.retained, D.defined,
    (fun t => (D.coupling t).map (f t)), ?_, D.volume_le, ?_⟩
  · intro t
    have h := (D.isCoupling t).map
      ((e i).slice _).symm.continuous.measurable
      ((e j).slice _).symm.continuous.measurable
    have hμ :
        (((e i).mapConjugateHeatFlow μ).probability
          (C.leftTime i j (D.commonTime t))).map
            ((e i).slice (C.leftTime i j (D.commonTime t))).symm =
          μ.probability (C.leftTime i j (D.commonTime t)) := by
      change ((μ.probability _).map ((e i).slice _)).map ((e i).slice _).symm = _
      rw [ProbabilityMeasure.map_map _ ((e i).slice _).symm.continuous.measurable
        ((e i).measurable_slice _), IsometryEquiv.symm_comp_self,
        ProbabilityMeasure.map_id]
    have hν :
        (((e j).mapConjugateHeatFlow ν).probability
          (C.rightTime i j (D.commonTime t))).map
            ((e j).slice (C.rightTime i j (D.commonTime t))).symm =
          ν.probability (C.rightTime i j (D.commonTime t)) := by
      change ((ν.probability _).map ((e j).slice _)).map ((e j).slice _).symm = _
      rw [ProbabilityMeasure.map_map _ ((e j).slice _).symm.continuous.measurable
        ((e j).measurable_slice _), IsometryEquiv.symm_comp_self,
        ProbabilityMeasure.map_id]
    exact (congrArg₂ (fun a b => ((D.coupling t).map (f t)).IsCoupling a b)
      (congrArg Subtype.val hμ) (congrArg Subtype.val hν)).mp h
  · intro s t hst
    calc
      _ = ∫⁻ p, (C.transportFlowIsometry e).kernelTransportCost i j
          (D.commonTime s) (D.commonTime t) hst (f t p) ∂D.coupling t :=
        lintegral_map
          ((C.transportFlowIsometry e).measurable_kernelTransportCost i j
            (D.commonTime s) (D.commonTime t) hst)
          (hf t)
      _ = ∫⁻ p, C.kernelTransportCost i j (D.commonTime s) (D.commonTime t) hst p
          ∂D.coupling t := by
        apply lintegral_congr
        intro p
        rcases p with ⟨x, y⟩
        change (C.transportFlowIsometry e).kernelTransportCost i j
            (D.commonTime s) (D.commonTime t) hst
              (((e i).slice _).symm x, ((e j).slice _).symm y) =
          C.kernelTransportCost i j (D.commonTime s) (D.commonTime t) hst
            (x, y)
        simpa only [IsometryEquiv.apply_symm_apply] using
          transportFlowIsometry_kernelTransportCost C e i j
            (D.commonTime s) (D.commonTime t) hst
            (((e i).slice _).symm x, ((e j).slice _).symm y)
      _ ≤ _ := D.kernel_cost_le s t hst

/-- Transporting a correspondence through a family of flow isometries
preserves existence of admissible comparisons at the same arbitrary real
radius and retained time set. -/
theorem nonempty_admissibleComparison_transportFlowIsometry_iff
    {ι : Type w} {I : ι → Set ℝ} {F G : ∀ i, MetricFlow.{u} (I i)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ i, FlowIsometry (G i) (F i))
    (i j : ι) (μ : (G i).ConjugateHeatFlow)
    (ν : (G j).ConjugateHeatFlow) (J : Set ℝ) (r : ℝ) :
    Nonempty ((C.transportFlowIsometry e).AdmissibleComparison i j μ ν J r) ↔
      Nonempty (C.AdmissibleComparison i j
        ((e i).mapConjugateHeatFlow μ) ((e j).mapConjugateHeatFlow ν) J r) := by
  constructor
  · rintro ⟨D⟩
    exact ⟨pushComparison C e i j μ ν D⟩
  · rintro ⟨D⟩
    exact ⟨pullComparison C e i j μ ν D⟩

end Bamler.MetricFlow.Correspondence
