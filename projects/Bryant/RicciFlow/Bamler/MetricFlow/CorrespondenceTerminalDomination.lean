/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondencePast
import RicciFlow.Bamler.MetricFlow.CorrespondenceCouplingTransfer
import RicciFlow.Bamler.MetricFlow.CorrespondenceSymmetry
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
import RicciFlow.MeasureTheory.Measure.CouplingReweight
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMixture
import RicciFlow.MeasureTheory.WassersteinOne.AmbientOptimalCoupling
/-! # Replacing conjugate heat flows by dominated ones inside a correspondence
Journal Lemma 6.16 with Claim 6.16.1. Two conjugate heat flows, one of whose terminal
probabilities at a designated time `T` is dominated by a constant multiple of the corresponding
terminal probability of a second pair of flows, are as close within the correspondence as four
times that constant times the within-distance of the second pair plus the ambient transport
distance of the new terminal probabilities. Every comparison time lies at or before `T`.
The actual comparison couplings are reweighted by a bounded density, and the new couplings at
each time are optimal couplings of the embedded probabilities, whose cost is controlled by
mixing the backward kernels against an optimal terminal coupling (Claim 6.16.1).
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal Topology
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}

private theorem comap_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel β γ) {f : α → β} (hf : Measurable f) (m : Measure α) :
    κ.comap f hf ∘ₘ m = κ ∘ₘ m.map f := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe κ hs) hf]
  rfl

/-- The ambient cross distance at a common time is measurable on the product of the slices. -/
private theorem measurable_crossDistance (C : Correspondence.{u, v} F A) (i j : ι)
    (t : C.commonTimes i j) :
    Measurable (fun p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t) =>
      edist (C.embedding i ⟨t, t.2.1⟩ p.1) (C.embedding j ⟨t, t.2.2⟩ p.2)) :=
  ((C.isometry_embedding i ⟨t, t.2.1⟩).continuous.comp continuous_fst).edist
    ((C.isometry_embedding j ⟨t, t.2.2⟩).continuous.comp continuous_snd) |>.measurable

/-- Claim 6.16.1: the embedded probabilities of two conjugate heat flows at an earlier time are
at ambient transport distance at most the averaged backward-kernel cost of any terminal
coupling of their terminal probabilities. -/
theorem wassersteinOnePrimal_le_lintegral_kernelTransportCost (C : Correspondence.{u, v} F A)
    (i j : ι) (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow)
    (s t : C.commonTimes i j) (hst : s ≤ t)
    {q : Measure ((F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t))}
    (hq : q.IsCoupling (μ.probability (C.leftTime i j t)) (ν.probability (C.rightTime i j t))) :
    wassersteinOnePrimal ((μ.probability (C.leftTime i j s)).map (C.embedding i ⟨s, s.2.1⟩))
        ((ν.probability (C.rightTime i j s)).map (C.embedding j ⟨s, s.2.2⟩)) ≤
      ∫⁻ p, C.kernelTransportCost i j s t hst p ∂q := by
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  let ρ : ProbabilityMeasure ((F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)) :=
    ⟨q, this⟩
  let κ : Kernel ((F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t))
      ((F i).Slice (C.leftTime i j s)) :=
    ((F i).kernel (C.leftTime i j s) (C.leftTime i j t) hst).comap Prod.fst measurable_fst
  let η : Kernel ((F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t))
      ((F j).Slice (C.rightTime i j s)) :=
    ((F j).kernel (C.rightTime i j s) (C.rightTime i j t) hst).comap Prod.snd measurable_snd
  have hμ : μ.probability (C.leftTime i j s) = (κ ∘ₘ (ρ : Measure _)).toProbabilityMeasure := by
    apply Subtype.ext
    change (μ.probability (C.leftTime i j s) : Measure _) = κ ∘ₘ q
    rw [comap_comp, ← Measure.fst, hq.fst_eq]
    exact μ.reproduction _ _ hst
  have hν : ν.probability (C.rightTime i j s) = (η ∘ₘ (ρ : Measure _)).toProbabilityMeasure := by
    apply Subtype.ext
    change (ν.probability (C.rightTime i j s) : Measure _) = η ∘ₘ q
    rw [comap_comp, ← Measure.snd, hq.snd_eq]
    exact ν.reproduction _ _ hst
  rw [hμ, hν]
  exact wassersteinOnePrimal_map_mixtures_le_lintegral ρ κ η (C.isometry_embedding i _)
    (C.isometry_embedding j _)

variable (C : Correspondence.{u, v} F A) (i j : ι)
  (μ μ' : (F i).ConjugateHeatFlow) (ν ν' : (F j).ConjugateHeatFlow)

/-- The new comparison of journal Lemma 6.16 at radius `4 a r + r'`, built from an actual
comparison at radius `r` of the dominating flows and a terminal transport bound `r'`. -/
theorem nonempty_admissibleComparison_of_terminal_le_smul {J : Set ℝ} {T : ℝ}
    (hT : T ∈ C.commonTimes i j) (hTJ : T ∈ J) (hA : A ⊆ Iic T) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (hdom : (ν'.probability (C.rightTime i j ⟨T, hT⟩) : Measure _) ≤
      a • (ν.probability (C.rightTime i j ⟨T, hT⟩) :
        Measure ((F j).Slice (C.rightTime i j ⟨T, hT⟩))))
    {r r' : ℝ} (B : C.AdmissibleComparison i j μ ν J r)
    (hr' : wassersteinOnePrimal
        ((μ'.probability (C.leftTime i j ⟨T, hT⟩)).map (C.embedding i ⟨T, hT.1⟩))
        ((ν'.probability (C.rightTime i j ⟨T, hT⟩)).map (C.embedding j ⟨T, hT.2⟩)) <
      ENNReal.ofReal r') :
    Nonempty (C.AdmissibleComparison i j μ' ν' J (4 * a.toReal * r + r')) := by
  classical
  -- the domination constant is at least one
  have ha1 : 1 ≤ a := by
    have h := Measure.le_iff'.mp hdom univ
    simpa using h
  have hr : 0 < r := B.positive
  have hr'0 : 0 < r' := ENNReal.ofReal_pos.mp (zero_le.trans_lt hr')
  -- the terminal time is a comparison time
  let Tg : (A \ B.exceptional : Set ℝ) := ⟨T, B.retained hTJ⟩
  have hle (t : (A \ B.exceptional : Set ℝ)) : B.commonTime t ≤ B.commonTime Tg :=
    hA t.2.1
  -- domination at every comparison time
  have hdom' (t : (A \ B.exceptional : Set ℝ)) :
      (ν'.probability (C.rightTime i j (B.commonTime t))).toMeasure ≤
        a • (ν.probability (C.rightTime i j (B.commonTime t))).toMeasure :=
    ConjugateHeatFlow.le_smul_of_le (F j) ν' ν (C.rightTime i j (B.commonTime t))
      (C.rightTime i j (B.commonTime Tg)) (hle t) hdom
  -- reweighted couplings with the new second marginals
  choose q' hq'p hq's hq'c using fun t : (A \ B.exceptional : Set ℝ) =>
    (B.isCoupling t).exists_reweight_snd (hdom' t)
  -- optimal couplings of the new embedded probabilities
  choose qb hqb hqbc using fun t : (A \ B.exceptional : Set ℝ) =>
    exists_isCoupling_lintegral_edist_eq_of_isometry
      (μ'.probability (C.leftTime i j (B.commonTime t)))
      (ν'.probability (C.rightTime i j (B.commonTime t)))
      (C.isometry_embedding i ⟨t, (B.defined t.2).1⟩)
      (C.isometry_embedding j ⟨t, (B.defined t.2).2⟩)
  -- the reweighted couplings as couplings of probabilities
  have hq'coupling (t : (A \ B.exceptional : Set ℝ)) :
      (q' t).IsCoupling ((⟨(q' t).fst, inferInstance⟩ : ProbabilityMeasure _) : Measure _)
        (ν'.probability (C.rightTime i j (B.commonTime t)) : Measure _) :=
    ⟨rfl, hq's t⟩
  -- the two radius bounds of the reweighted couplings
  have hq'cost (s t : (A \ B.exceptional : Set ℝ)) (hst : s ≤ t) :
      (∫⁻ p, edist (C.embedding i ⟨t, (B.defined t.2).1⟩ p.1)
          (C.embedding j ⟨t, (B.defined t.2).2⟩ p.2) +
        C.kernelTransportCost i j (B.commonTime s) (B.commonTime t) hst p ∂q' t) ≤
        a * (ENNReal.ofReal r + ENNReal.ofReal r) := by
    refine (hq'c t _ ((measurable_crossDistance C i j _).add
      (C.measurable_kernelTransportCost i j _ _ hst))).trans ?_
    refine (congrArg (a * ·) (lintegral_add_left (measurable_crossDistance C i j (B.commonTime t))
      (C.kernelTransportCost i j (B.commonTime s) (B.commonTime t) hst))).trans_le ?_
    exact mul_le_mul' le_rfl (add_le_add (B.coupling_cost_le t) (B.kernel_cost_le s t hst))
  -- Claim 6.16.1 with the terminal optimal coupling
  have hclaim (t : (A \ B.exceptional : Set ℝ)) :
      (∫⁻ p, edist (C.embedding i ⟨t, (B.defined t.2).1⟩ p.1)
        (C.embedding j ⟨t, (B.defined t.2).2⟩ p.2) ∂qb t) ≤
        a * (ENNReal.ofReal r + ENNReal.ofReal r) + ENNReal.ofReal r' := by
    rw [hqbc t]
    refine (wassersteinOnePrimal_le_lintegral_kernelTransportCost C i j μ' ν' _ _ (hle t)
      (hqb Tg)).trans ?_
    refine (C.lintegral_kernelTransportCost_le_of_common_second i j _ _ (hle t) _ _ _
      (hq'coupling Tg) (hqb Tg)).trans ?_
    refine add_le_add (hq'cost t Tg (hle t)) ?_
    rw [hqbc Tg]
    exact hr'.le
  refine ⟨{
    positive := by positivity
    exceptional := B.exceptional
    measurable_exceptional := B.measurable_exceptional
    exceptional_subset := B.exceptional_subset
    retained := B.retained
    defined := B.defined
    coupling := qb
    isCoupling := hqb
    volume_le := B.volume_le.trans (ENNReal.ofReal_le_ofReal (by
      have h1 : 1 ≤ a.toReal := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ha ha1
      have hRr : r ≤ 4 * a.toReal * r + r' := by nlinarith
      nlinarith [mul_le_mul hRr hRr hr.le (hr.le.trans hRr)]))
    kernel_cost_le := fun s t hst => ?_ }⟩
  have hR : ENNReal.ofReal (4 * a.toReal * r + r') =
      4 * a * ENNReal.ofReal r + ENNReal.ofReal r' := by
    rw [ENNReal.ofReal_add (by positivity) hr'0.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal ha]
    norm_num
  rw [hR]
  refine (C.lintegral_kernelTransportCost_le_of_common_second i j _ _ hst _ _ _
    (hq'coupling t) (hqb t)).trans ?_
  calc
    _ ≤ a * (ENNReal.ofReal r + ENNReal.ofReal r) +
        (a * (ENNReal.ofReal r + ENNReal.ofReal r) + ENNReal.ofReal r') :=
      add_le_add (hq'cost s t hst) (hclaim t)
    _ = 4 * a * ENNReal.ofReal r + ENNReal.ofReal r' := by ring

/-- Journal Lemma 6.16, with the domination on the second flow and every comparison time at or
before the designated time `T`: four times the domination constant times the within-distance
of the dominating flows plus the terminal ambient transport distance bounds the within-distance
of the dominated flows. -/
theorem fDistanceWithin_le_of_terminal_le_smul {J : Set ℝ} {T : ℝ}
    (hT : T ∈ C.commonTimes i j) (hTJ : T ∈ J) (hA : A ⊆ Iic T) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (hdom : (ν'.probability (C.rightTime i j ⟨T, hT⟩) : Measure _) ≤
      a • (ν.probability (C.rightTime i j ⟨T, hT⟩) :
        Measure ((F j).Slice (C.rightTime i j ⟨T, hT⟩)))) :
    C.fDistanceWithin i j μ' ν' J ≤ 4 * a * C.fDistanceWithin i j μ ν J +
      wassersteinOnePrimal
        ((μ'.probability (C.leftTime i j ⟨T, hT⟩)).map (C.embedding i ⟨T, hT.1⟩))
        ((ν'.probability (C.rightTime i j ⟨T, hT⟩)).map (C.embedding j ⟨T, hT.2⟩)) := by
  set d := C.fDistanceWithin i j μ ν J
  set W := wassersteinOnePrimal
    ((μ'.probability (C.leftTime i j ⟨T, hT⟩)).map (C.embedding i ⟨T, hT.1⟩))
    ((ν'.probability (C.rightTime i j ⟨T, hT⟩)).map (C.embedding j ⟨T, hT.2⟩))
  have ha1 : 1 ≤ a := by
    have h := Measure.le_iff'.mp hdom univ
    simpa using h
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le ha1).ne'
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have h4a : (4 * a + 1 : ℝ≥0∞) ≠ ∞ := by
    simp [ENNReal.mul_eq_top, ha]
  have h4a0 : (4 * a + 1 : ℝ≥0∞) ≠ 0 := by simp
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / (4 * a + 1)
  have hδ : 0 < δ := ENNReal.div_pos (by exact_mod_cast hε.ne') h4a
  have hδtop : δ ≠ ∞ := ENNReal.div_ne_top ENNReal.coe_ne_top h4a0
  have hd : d ≠ ∞ := by
    intro h
    apply hfin.ne
    rw [h, ENNReal.mul_top (mul_ne_zero (by norm_num) ha0), top_add]
  have hW : W ≠ ∞ := (lt_of_le_of_lt le_add_self hfin).ne
  obtain ⟨r, ⟨B⟩, hrlt⟩ := fDistanceWithin_lt_iff.mp (ENNReal.lt_add_right hd hδ.ne')
  have hW' : W < ENNReal.ofReal (W + δ).toReal := by
    rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hW, hδtop⟩)]
    exact ENNReal.lt_add_right hW hδ.ne'
  obtain ⟨B'⟩ := nonempty_admissibleComparison_of_terminal_le_smul C i j μ μ' ν ν' hT hTJ hA ha
    hdom B hW'
  refine (fDistanceWithin_le_of_comparison B').trans ?_
  rw [ENNReal.ofReal_add (by positivity [B.positive.le]) ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hW, hδtop⟩), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal ha]
  calc
    _ ≤ ENNReal.ofReal 4 * a * (d + δ) + (W + δ) := by
      gcongr
    _ = 4 * a * d + W + (4 * a + 1) * δ := by norm_num; ring
    _ = 4 * a * d + W + ε := by
      rw [ENNReal.mul_div_cancel h4a0 h4a]

/-- Journal Lemma 6.16 with the domination on the first flow, as printed, and every comparison
time at or before the designated time `T`. -/
theorem fDistanceWithin_le_of_terminal_le_smul_left {J : Set ℝ} {T : ℝ}
    (hT : T ∈ C.commonTimes i j) (hTJ : T ∈ J) (hA : A ⊆ Iic T) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (hdom : (μ'.probability (C.leftTime i j ⟨T, hT⟩) : Measure _) ≤
      a • (μ.probability (C.leftTime i j ⟨T, hT⟩) :
        Measure ((F i).Slice (C.leftTime i j ⟨T, hT⟩)))) :
    C.fDistanceWithin i j μ' ν' J ≤ 4 * a * C.fDistanceWithin i j μ ν J +
      wassersteinOnePrimal
        ((μ'.probability (C.leftTime i j ⟨T, hT⟩)).map (C.embedding i ⟨T, hT.1⟩))
        ((ν'.probability (C.rightTime i j ⟨T, hT⟩)).map (C.embedding j ⟨T, hT.2⟩)) := by
  have h := fDistanceWithin_le_of_terminal_le_smul C j i ν ν' μ μ' ⟨hT.2, hT.1⟩ hTJ hA ha hdom
  rw [fDistanceWithin_comm, fDistanceWithin_comm (μ := μ)]
  refine h.trans_eq (congrArg _ ?_)
  exact wassersteinOnePrimal_map_comm _ _ (C.isometry_embedding j _) (C.isometry_embedding i _)

/-- Journal Lemma 6.16 as printed: new conjugate heat flows on the pasts of a designated time
`T`, the first dominated at `T` by a constant multiple of the first original flow, are as close
within the past correspondence, retaining the past part of `J`, as four times that constant
times the original within-distance plus the terminal ambient transport distance. The designated
time must be retained. -/
theorem fDistanceWithin_past_le_of_terminal_le_smul {J : Set ℝ} {T : ℝ}
    (hT : T ∈ C.commonTimes i j) (hTJ : T ∈ J)
    (μ'' : ((F i).restrict (inter_subset_left : I i ∩ Iic T ⊆ I i)).ConjugateHeatFlow)
    (ν'' : ((F j).restrict (inter_subset_left : I j ∩ Iic T ⊆ I j)).ConjugateHeatFlow)
    {a : ℝ≥0∞} (ha : a ≠ ∞)
    (hdom : (μ''.probability ⟨T, C.subset_domain i hT.1, mem_Iic.mpr le_rfl⟩).toMeasure ≤
      a • (μ.probability ⟨T, C.subset_domain i hT.1⟩).toMeasure) :
    (C.past T).fDistanceWithin i j μ'' ν'' (J ∩ Iic T) ≤
      4 * a * C.fDistanceWithin i j μ ν J +
        wassersteinOnePrimal
          ((μ''.probability ⟨T, C.subset_domain i hT.1, mem_Iic.mpr le_rfl⟩).map
            (C.embedding i ⟨T, hT.1⟩))
          ((ν''.probability ⟨T, C.subset_domain j hT.2, mem_Iic.mpr le_rfl⟩).map
            (C.embedding j ⟨T, hT.2⟩)) := by
  have hT' : T ∈ (C.past T).commonTimes i j :=
    ⟨⟨hT.1, mem_Iic.mpr le_rfl⟩, ⟨hT.2, mem_Iic.mpr le_rfl⟩⟩
  have hTJ' : T ∈ J ∩ Iic T := ⟨hTJ, mem_Iic.mpr le_rfl⟩
  refine (fDistanceWithin_le_of_terminal_le_smul_left (C.past T) i j
    (μ.restrict (F i) inter_subset_left) μ'' (ν.restrict (F j) inter_subset_left) ν'' hT' hTJ'
    inter_subset_right ha hdom).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul' le_rfl (fDistanceWithin_past_le T)
end Bamler.MetricFlow.Correspondence
