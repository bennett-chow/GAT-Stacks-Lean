/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.Bamler.MetricFlow.CorrespondenceCostLaws
import RicciFlow.Bamler.MetricFlow.Transport
/-! # Local backward-kernel control from within-correspondence distance
Journal Lemma 5.15. Integration over one terminal ball avoids an unattained-distance
argument and gives a stronger four-radius estimate. All costs are extended-valued.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set
open scoped ENNReal
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}

/-- The actual mapped backward-kernel cost has a uniform additive spatial modulus,
including infinite costs, in every metric correspondence ambient. -/
theorem kernelTransportCost_le_add_source_edists
    (C : Correspondence.{u, v} F A) (i j : ι) (s t : C.commonTimes i j) (hst : s ≤ t)
    (p q : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)) :
    C.kernelTransportCost i j s t hst p ≤
      C.kernelTransportCost i j s t hst q + edist p.1 q.1 + edist p.2 q.2 := by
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
    _ = _ := by ac_rfl

private theorem local_ball_pointwise
    (C : Correspondence.{u, v} F A) (i j : ι) (s t : C.commonTimes i j) (hst : s ≤ t)
    (p q : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)) :
    C.kernelTransportCost i j s t hst p ≤
      (C.kernelTransportCost i j s t hst q +
        edist (C.embedding i ⟨t, t.2.1⟩ q.1) (C.embedding j ⟨t, t.2.2⟩ q.2)) +
      (edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2) +
        2 * edist p.1 q.1) := by
  let a := C.embedding i ⟨t, t.2.1⟩
  let b := C.embedding j ⟨t, t.2.2⟩
  have hb : edist p.2 q.2 ≤ edist (a p.1) (b p.2) + edist p.1 q.1 +
      edist (a q.1) (b q.2) := by
    calc
      _ = edist (b p.2) (b q.2) := ((C.isometry_embedding j _).edist_eq _ _).symm
      _ ≤ edist (b p.2) (a p.1) + edist (a p.1) (b q.2) := edist_triangle _ _ _
      _ ≤ edist (b p.2) (a p.1) + (edist (a p.1) (a q.1) + edist (a q.1) (b q.2)) :=
        add_le_add le_rfl (edist_triangle _ _ _)
      _ = _ := (congrArg₂ (· + ·) (edist_comm (b p.2) (a p.1))
        (congrArg (fun z => z + edist (a q.1) (b q.2))
          ((C.isometry_embedding i ⟨t, t.2.1⟩).edist_eq p.1 q.1))).trans
            (add_assoc _ _ _).symm
  exact (C.kernelTransportCost_le_add_source_edists i j s t hst p q).trans
    ((add_le_add le_rfl hb).trans_eq (by rw [two_mul]; ac_rfl))

/-- Integrating over the first source ball gives a weighted kernel bound directly in
terms of the extended within-distance. This includes zero ball mass and arbitrary radius. -/
theorem kernelTransportCost_mul_ball_mass_le
    (C : Correspondence.{u, v} F A) (i j : ι) (s t : C.commonTimes i j) (hst : s ≤ t)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow)
    {J : Set ℝ} (hs : (s : ℝ) ∈ J) (ht : (t : ℝ) ∈ J)
    (p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)) (r : ℝ) :
    C.kernelTransportCost i j s t hst p *
      (μ.probability (C.leftTime i j t) : Measure _) (Metric.ball p.1 r) ≤
      2 * C.fDistanceWithin i j μ ν J +
        (edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2) +
          2 * ENNReal.ofReal r) *
        (μ.probability (C.leftTime i j t) : Measure _) (Metric.ball p.1 r) := by
  simp only [fDistanceWithin, ENNReal.mul_iInf_of_ne (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ENNReal.iInf_add]
  apply le_iInf
  intro a
  apply le_iInf
  rintro ⟨B⟩
  let s' : (A \ B.exceptional : Set ℝ) := ⟨s, B.retained hs⟩
  let t' : (A \ B.exceptional : Set ℝ) := ⟨t, B.retained ht⟩
  let X := (F i).Slice (C.leftTime i j t)
  let Y := (F j).Slice (C.rightTime i j t)
  let q : Measure (X × Y) := B.coupling t'
  let V : Set (X × Y) := Prod.fst ⁻¹' Metric.ball p.1 r
  let f := C.kernelTransportCost i j s t hst
  let d := fun z : X × Y =>
    edist (C.embedding i ⟨t, t.2.1⟩ z.1) (C.embedding j ⟨t, t.2.2⟩ z.2)
  let c := d p + 2 * ENNReal.ofReal r
  have hq : q.IsCoupling (μ.probability (C.leftTime i j t))
      (ν.probability (C.rightTime i j t)) := B.isCoupling t'
  have hV : MeasurableSet V := Metric.isOpen_ball.measurableSet.preimage measurable_fst
  have hmass : q V = (μ.probability (C.leftTime i j t) : Measure X) (Metric.ball p.1 r) := by
    rw [← hq.fst_eq, Measure.fst, Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
  have hf : Measurable f := C.measurable_kernelTransportCost i j s t hst
  have hd : Measurable d :=
    ((C.isometry_embedding i ⟨t, t.2.1⟩).continuous.comp continuous_fst).edist
      ((C.isometry_embedding j ⟨t, t.2.2⟩).continuous.comp continuous_snd) |>.measurable
  have hbound : ∀ z ∈ V, f p ≤ (f z + d z) + c := by
    intro z hz
    have he : edist p.1 z.1 ≤ ENNReal.ofReal r := by
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      exact (by simpa only [V, mem_preimage, Metric.mem_ball, dist_comm] using hz :
        dist p.1 z.1 < r).le
    exact (local_ball_pointwise C i j s t hst p z).trans
      (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl he)))
  calc
    _ = ∫⁻ _ in V, f p ∂q := by
      simp only [lintegral_const, Measure.restrict_apply_univ, hmass]
      rfl
    _ ≤ ∫⁻ z in V, (f z + d z) + c ∂q :=
      lintegral_mono_ae ((ae_restrict_iff' hV).mpr (Filter.Eventually.of_forall hbound))
    _ = (∫⁻ z in V, f z + d z ∂q) + c * q V := by
      exact (lintegral_add_left (μ := q.restrict V) (hf.add hd) (fun _ => c)).trans
        (congrArg (fun z => (∫⁻ z in V, f z + d z ∂q) + z)
          (by simp only [lintegral_const, Measure.restrict_apply_univ]))
    _ ≤ (∫⁻ z, f z + d z ∂q) + c * q V :=
      add_le_add (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)) le_rfl
    _ = ((∫⁻ z, f z ∂q) + ∫⁻ z, d z ∂q) + c * q V := by rw [lintegral_add_left hf]
    _ ≤ (ENNReal.ofReal a + ENNReal.ofReal a) + c * q V :=
      add_le_add (add_le_add (B.kernel_cost_le s' t' hst) (B.coupling_cost_le t')) le_rfl
    _ = _ := by rw [two_mul, hmass]

/-- A positive lower bound on first-ball mass converts within-distance control into
pointwise kernel control. The distance hypothesis is non-strict. -/
theorem kernelTransportCost_le_four_mul_of_local_mass
    (C : Correspondence.{u, v} F A) (i j : ι) (s t : C.commonTimes i j) (hst : s ≤ t)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow)
    {J : Set ℝ} (hs : (s : ℝ) ∈ J) (ht : (t : ℝ) ∈ J)
    (p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t))
    {δ r : ℝ} (hδ : 0 < δ)
    (hD : C.fDistanceWithin i j μ ν J ≤ ENNReal.ofReal (δ * r))
    (hp : edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2) ≤
      ENNReal.ofReal r)
    (hmass : ENNReal.ofReal (2 * δ) ≤
      (μ.probability (C.leftTime i j t) : Measure _) (Metric.ball p.1 r)) :
    C.kernelTransportCost i j s t hst p ≤ ENNReal.ofReal (4 * r) := by
  let m := (μ.probability (C.leftTime i j t) : Measure _) (Metric.ball p.1 r)
  have hm0 : m ≠ 0 :=
    ne_of_gt ((ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * δ)).trans_le hmass)
  have hmfin : m ≠ ⊤ := measure_ne_top _ _
  have hsmall : 2 * C.fDistanceWithin i j μ ν J ≤ ENNReal.ofReal r * m := by
    calc
      _ ≤ 2 * ENNReal.ofReal (δ * r) := mul_le_mul' le_rfl hD
      _ = ENNReal.ofReal r * ENNReal.ofReal (2 * δ) := by
        rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
        ring
      _ ≤ _ := mul_le_mul' le_rfl hmass
  apply (ENNReal.mul_le_mul_iff_left hm0 hmfin).mp
  calc
    _ ≤ 2 * C.fDistanceWithin i j μ ν J +
        (edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2) +
          2 * ENNReal.ofReal r) * m :=
      C.kernelTransportCost_mul_ball_mass_le i j s t hst μ ν hs ht p r
    _ ≤ ENNReal.ofReal r * m + (ENNReal.ofReal r + 2 * ENNReal.ofReal r) * m :=
      add_le_add hsmall (mul_le_mul' (add_le_add hp le_rfl) le_rfl)
    _ = ENNReal.ofReal (4 * r) * m := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
      ring

/-- Journal Lemma 5.15, with its non-strict distance hypothesis and source constant.
It follows from the stronger four-radius bound without assuming distance attainment. -/
theorem kernelTransportCost_le_seven_mul_of_local_mass
    (C : Correspondence.{u, v} F A) (i j : ι) (s t : C.commonTimes i j) (hst : s ≤ t)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow)
    {J : Set ℝ} (hs : (s : ℝ) ∈ J) (ht : (t : ℝ) ∈ J)
    (p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t))
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hD : C.fDistanceWithin i j μ ν J ≤ ENNReal.ofReal (δ * r))
    (hp : edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2) ≤
      ENNReal.ofReal r)
    (hmass : ENNReal.ofReal (2 * δ) ≤
      (μ.probability (C.leftTime i j t) : Measure _) (Metric.ball p.1 r)) :
    C.kernelTransportCost i j s t hst p ≤ ENNReal.ofReal (7 * r) :=
  (C.kernelTransportCost_le_four_mul_of_local_mass i j s t hst μ ν hs ht p hδ hD hp hmass).trans
    (ENNReal.ofReal_le_ofReal (by linarith))
end Bamler.MetricFlow.Correspondence
