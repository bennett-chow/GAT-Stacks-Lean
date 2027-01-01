/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.Bamler.MetricFlow.CorrespondenceCostLaws
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.MeasureTheory.Measure.CouplingGluing
import RicciFlow.MeasureTheory.Measure.CouplingMap
/-! # Transferring backward-kernel bounds between actual couplings
Journal Lemmas 5.16 and 5.17. Costs may be infinite, and the original coupling
and its replacement need not be optimal. The distance infimum need not be attained.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  (C : Correspondence.{u, v} F A) (i j : ι) (s t : C.commonTimes i j) (hst : s ≤ t)

private theorem transfer_pointwise
    (x x' : (F i).Slice (C.leftTime i j t)) (y : (F j).Slice (C.rightTime i j t)) :
    C.kernelTransportCost i j s t hst (x', y) ≤
      (edist (C.embedding i ⟨t, t.2.1⟩ x) (C.embedding j ⟨t, t.2.2⟩ y) +
        C.kernelTransportCost i j s t hst (x, y)) +
      edist (C.embedding i ⟨t, t.2.1⟩ x') (C.embedding j ⟨t, t.2.2⟩ y) := by
  let μ (z : (F i).Slice (C.leftTime i j t)) :=
    (F i).kernelProbability (C.leftTime i j s) (C.leftTime i j t) hst z
  let ν := (F j).kernelProbability (C.rightTime i j s) (C.rightTime i j t) hst y
  let a := C.embedding i ⟨s, s.2.1⟩
  let b := C.embedding j ⟨s, s.2.2⟩
  have ha := C.isometry_embedding i ⟨s, s.2.1⟩
  have hb := C.isometry_embedding j ⟨s, s.2.2⟩
  have hleft : wassersteinOnePrimal ((μ x').map a) ((μ x).map a) ≤ edist x' x := by
    rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ ha]
    exact (F i).wassersteinOnePrimal_kernel_le_edist _ _ hst _ _
  calc
    _ ≤ wassersteinOnePrimal ((μ x').map a) ((μ x).map a) +
        wassersteinOnePrimal ((μ x).map a) (ν.map b) :=
      wassersteinOnePrimal_map_triangle _ _ _ ha ha hb
    _ ≤ edist x' x + C.kernelTransportCost i j s t hst (x, y) :=
      add_le_add hleft le_rfl
    _ = edist (C.embedding i ⟨t, t.2.1⟩ x') (C.embedding i ⟨t, t.2.1⟩ x) +
        C.kernelTransportCost i j s t hst (x, y) := by
      rw [(C.isometry_embedding i _).edist_eq]
    _ ≤ (edist (C.embedding i ⟨t, t.2.1⟩ x') (C.embedding j ⟨t, t.2.2⟩ y) +
        edist (C.embedding j ⟨t, t.2.2⟩ y) (C.embedding i ⟨t, t.2.1⟩ x)) +
        C.kernelTransportCost i j s t hst (x, y) := add_le_add (edist_triangle _ _ _) le_rfl
    _ = (edist (C.embedding i ⟨t, t.2.1⟩ x') (C.embedding j ⟨t, t.2.2⟩ y) +
        edist (C.embedding i ⟨t, t.2.1⟩ x) (C.embedding j ⟨t, t.2.2⟩ y)) +
        C.kernelTransportCost i j s t hst (x, y) :=
      congrArg (fun z => (edist (C.embedding i ⟨t, t.2.1⟩ x')
        (C.embedding j ⟨t, t.2.2⟩ y) + z) + C.kernelTransportCost i j s t hst (x, y))
        (edist_comm (C.embedding j ⟨t, t.2.2⟩ y) (C.embedding i ⟨t, t.2.1⟩ x))
    _ = _ := by ac_rfl

/-- Journal Lemma 5.16: replacing a terminal coupling with another coupling
having the same second marginal changes its averaged backward-kernel cost
by at most the two terminal ambient distance costs. -/
theorem lintegral_kernelTransportCost_le_of_common_second
    (μ μ' : ProbabilityMeasure ((F i).Slice (C.leftTime i j t)))
    (ν : ProbabilityMeasure ((F j).Slice (C.rightTime i j t)))
    {q q' : Measure ((F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t))}
    (hq : q.IsCoupling μ ν) (hq' : q'.IsCoupling μ' ν) :
    ∫⁻ p, C.kernelTransportCost i j s t hst p ∂q' ≤
      (∫⁻ p, edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2) +
        C.kernelTransportCost i j s t hst p ∂q) +
      ∫⁻ p, edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2) ∂q' := by
  obtain ⟨Q, hQ, hfirst, hlast, _⟩ :=
    Measure.exists_joint_of_isCoupling
      (μ : Measure ((F i).Slice (C.leftTime i j t)))
      (ν : Measure ((F j).Slice (C.rightTime i j t)))
      (μ' : Measure ((F i).Slice (C.leftTime i j t))) hq hq'.swap
  have hsecond : Q.map (fun p => (p.2, p.1.2)) = q' := by
    have h := congrArg (fun m => m.map Prod.swap) hlast
    rw [Measure.map_map measurable_swap (measurable_fst.snd.prodMk measurable_snd),
      Measure.map_map measurable_swap measurable_swap] at h
    exact h.trans Measure.map_id
  let f := C.kernelTransportCost i j s t hst
  let d := fun p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t) =>
    edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2)
  have hf : Measurable f := C.measurable_kernelTransportCost i j s t hst
  have hd : Measurable d :=
    ((C.isometry_embedding i ⟨t, t.2.1⟩).continuous.comp continuous_fst).edist
      ((C.isometry_embedding j ⟨t, t.2.2⟩).continuous.comp continuous_snd) |>.measurable
  have heq (g) (hg : Measurable g) :
      (∫⁻ p, g (p.2, p.1.2) ∂Q) = ∫⁻ p, g p ∂q' := by
    exact (lintegral_map (μ := Q) hg (measurable_snd.prodMk measurable_fst.snd)).symm.trans
      (congrArg (fun m => ∫⁻ p, g p ∂m) hsecond)
  have heqfirst : (∫⁻ p, (d + f) p.1 ∂Q) = ∫⁻ p, (d + f) p ∂q := by
    exact (lintegral_map (μ := Q) (hd.add hf) measurable_fst).symm.trans
      (congrArg (fun m => ∫⁻ p, (d + f) p ∂m) hfirst)
  calc
    _ = ∫⁻ p, f (p.2, p.1.2) ∂Q := (heq f hf).symm
    _ ≤ ∫⁻ p, (d + f) p.1 + d (p.2, p.1.2) ∂Q :=
      lintegral_mono fun p => transfer_pointwise C i j s t hst p.1.1 p.2 p.1.2
    _ = (∫⁻ p, (d + f) p.1 ∂Q) + ∫⁻ p, d (p.2, p.1.2) ∂Q :=
      lintegral_add_left ((hd.add hf).comp measurable_fst) _
    _ = _ := congrArg₂ (· + ·) heqfirst (heq d hd)

/-- Journal Lemma 5.17, for any retained set containing both times: every actual
terminal coupling has averaged backward-kernel cost at most its terminal
ambient distance cost plus twice the within-correspondence distance. -/
theorem lintegral_kernelTransportCost_le_cost_add_twice_fDistanceWithin
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow)
    {J : Set ℝ} (hs : (s : ℝ) ∈ J) (ht : (t : ℝ) ∈ J)
    {q : Measure ((F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t))}
    (hq : q.IsCoupling (μ.probability (C.leftTime i j t))
      (ν.probability (C.rightTime i j t))) :
    ∫⁻ p, C.kernelTransportCost i j s t hst p ∂q ≤
      (∫⁻ p, edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2) ∂q) +
        2 * C.fDistanceWithin i j μ ν J := by
  simp only [fDistanceWithin, ENNReal.mul_iInf_of_ne (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ENNReal.add_iInf]
  apply le_iInf
  intro r
  apply le_iInf
  rintro ⟨B⟩
  let s' : (A \ B.exceptional : Set ℝ) := ⟨s, B.retained hs⟩
  let t' : (A \ B.exceptional : Set ℝ) := ⟨t, B.retained ht⟩
  have hbase := C.lintegral_kernelTransportCost_le_of_common_second i j s t hst
    (μ.probability (C.leftTime i j t)) (μ.probability (C.leftTime i j t))
    (ν.probability (C.rightTime i j t)) (B.isCoupling t') hq
  have hd : Measurable (fun p : (F i).Slice (C.leftTime i j t) ×
      (F j).Slice (C.rightTime i j t) =>
      edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2)) :=
    ((C.isometry_embedding i ⟨t, t.2.1⟩).continuous.comp continuous_fst).edist
      ((C.isometry_embedding j ⟨t, t.2.2⟩).continuous.comp continuous_snd) |>.measurable
  rw [lintegral_add_left hd] at hbase
  exact hbase.trans ((add_le_add (add_le_add (B.coupling_cost_le t')
    (B.kernel_cost_le s' t' hst)) le_rfl).trans_eq (by rw [two_mul]; ac_rfl))
end Bamler.MetricFlow.Correspondence
