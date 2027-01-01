/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCostLaws
import RicciFlow.Bamler.MetricFlow.Transport
/-! # Uniform spatial modulus for backward-kernel costs
The extended cost varies by at most twice the terminal product distance.
No finite-moment hypothesis is needed.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set
open scoped ENNReal
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}

/-- The actual mapped backward-kernel cost has a uniform additive spatial modulus,
including infinite costs, in every metric correspondence ambient. -/
theorem kernelTransportCost_le_add_edist
    (C : Correspondence.{u, v} F A) (i j : ι) (s t : C.commonTimes i j) (hst : s ≤ t)
    (p q : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)) :
    C.kernelTransportCost i j s t hst p ≤
      C.kernelTransportCost i j s t hst q + 2 * edist p q := by
  let μ (x : (F i).Slice (C.leftTime i j t)) :=
    (F i).kernelProbability (C.leftTime i j s) (C.leftTime i j t) hst x
  let ν (y : (F j).Slice (C.rightTime i j t)) :=
    (F j).kernelProbability (C.rightTime i j s) (C.rightTime i j t) hst y
  let a := C.embedding i ⟨s, s.2.1⟩
  let b := C.embedding j ⟨s, s.2.2⟩
  have ha := C.isometry_embedding i ⟨s, s.2.1⟩
  have hb := C.isometry_embedding j ⟨s, s.2.2⟩
  have hleft : wassersteinOnePrimal ((μ p.1).map a) ((μ q.1).map a) ≤ edist p.1 q.1 := by
    rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ ha]
    exact (F i).wassersteinOnePrimal_kernel_le_edist _ _ hst _ _
  have hright : wassersteinOnePrimal ((ν q.2).map b) ((ν p.2).map b) ≤ edist p.2 q.2 := by
    rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hb, edist_comm]
    exact (F j).wassersteinOnePrimal_kernel_le_edist _ _ hst _ _
  calc
    _ ≤ wassersteinOnePrimal ((μ p.1).map a) ((μ q.1).map a) +
        wassersteinOnePrimal ((μ q.1).map a) ((ν p.2).map b) :=
      wassersteinOnePrimal_map_triangle _ _ _ ha ha hb
    _ ≤ edist p.1 q.1 + (wassersteinOnePrimal ((μ q.1).map a) ((ν q.2).map b) +
        wassersteinOnePrimal ((ν q.2).map b) ((ν p.2).map b)) :=
      add_le_add hleft (wassersteinOnePrimal_map_triangle _ _ _ ha hb hb)
    _ ≤ edist p.1 q.1 + (C.kernelTransportCost i j s t hst q + edist p.2 q.2) :=
      add_le_add le_rfl (add_le_add le_rfl hright)
    _ ≤ edist p q + (C.kernelTransportCost i j s t hst q + edist p q) :=
      add_le_add (by exact le_max_left _ _) (add_le_add le_rfl (by exact le_max_right _ _))
    _ = _ := by rw [two_mul]; ac_rfl
end Bamler.MetricFlow.Correspondence
