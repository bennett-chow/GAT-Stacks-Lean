/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairRescalingDistance
import RicciFlow.Bamler.MetricFlow.CorrespondenceTruncation
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr
import RicciFlow.Bamler.MetricFlow.FlowIsometryRescaling
import RicciFlow.Bamler.MetricFlow.CorrespondenceFlowIsometry

/-! # Point convergence under parabolic rescaling and truncation

Bamler II, arXiv:2003.07708v2, Definition 6.10 (convergence of points within a correspondence,
through the backward kernels on the strict pasts) and Lemma 3.4 (parabolic rescaling).

* `ShiftCorr.pointConvergesWithin_parabolicRescale`: points converging within `C` give rescaled
  points converging within `C.parabolicRescale c t₀`; the exceptional sets are the rescaled ones
  and the ambient `W₁` distances are multiplied by `c`.
* `ShiftCorr.pointConvergesWithin_truncate`: points converging within `C` converge within the
  truncation `C.truncate S hS hB` to a measurable ambient set `B`, if each truncation contains the
  times of `B` before the point; the exceptional sets are intersected with `B`.
* `ShiftCorr.pointConvergesWithin_reindex_congr`: convergence within `C.reindex f` depends on `f`
  only through its values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped NNReal ENNReal Topology

universe u v w

namespace RicciFlow.Bamler.Structure.ShiftCorr

/-- A space-time point is unchanged by relabelling its time along an equality. -/
theorem spaceTime_mk_sliceCongr {I : Set ℝ} (F : MetricFlow.{u} I) {s t : I} (h : s = t)
    (x : F.Slice s) : (⟨t, F.sliceCongr h x⟩ : F.SpaceTime) = ⟨s, x⟩ := by
  subst h
  rfl

/-- Convergence within `C.reindex f` depends on `f` only through its values, for
heterogeneously equal families of points. -/
theorem pointConvergesWithin_reindex_congr {ι : Type w} {I : ι → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ} {C : Correspondence.{u, v} F A} {J : Set ℝ}
    {f f' : Option ℕ → ι} (hf : f = f')
    {x : ∀ o, (F (f o)).SpaceTime} {x' : ∀ o, (F (f' o)).SpaceTime} (hx : HEq x x')
    (hc : (C.reindex f).PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J) :
    (C.reindex f').PointConvergesWithin (fun o => (x' o).time) (fun o => (x' o).point) J := by
  subst hf
  cases hx
  exact hc

/-- Reindexing commutes with transport along flow isometries. -/
theorem reindex_transportFlowIsometry {ι κ : Type w} {I : ι → Set ℝ}
    {F G : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (e : ∀ i, FlowIsometry (G i) (F i)) (f : κ → ι) :
    (C.transportFlowIsometry e).reindex f = (C.reindex f).transportFlowIsometry fun k => e (f k) :=
  rfl

/-- Reindexing commutes with truncation. -/
theorem reindex_truncate {ι κ : Type w} {I : ι → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (S : ι → Set ℝ) (hS : ∀ i, S i ⊆ I i) {B : Set ℝ} (hB : B ⊆ A) (f : κ → ι) :
    (C.truncate S hS hB).reindex f =
      (C.reindex f).truncate (fun k => S (f k)) (fun k => hS (f k)) hB :=
  rfl

/-- Reindexing commutes with parabolic rescaling. -/
theorem reindex_parabolicRescale {ι κ : Type w} {I : ι → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ} (C : Correspondence.{u, v} F A)
    (c : ℝ≥0) [NeZero c] (t₀ : ℝ) (f : κ → ι) :
    (C.parabolicRescale c t₀).reindex f = (C.reindex f).parabolicRescale c t₀ :=
  rfl

variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- **Point convergence passes to a truncation** over a measurable ambient set `B`, when each
truncation `S o` contains the times of `B` in `I o` before the point. -/
theorem pointConvergesWithin_truncate (C : Correspondence.{u, v} F A)
    (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o) {B : Set ℝ} (hB : B ⊆ A)
    (hBm : MeasurableSet B) (Z : ∀ o, ((F o).restrict (hS o)).SpaceTime)
    (hdown : ∀ o, ∀ s ∈ B, s ∈ I o → s ∈ S o)
    (h : C.PointConvergesWithin (fun o => (⟨((Z o).time : ℝ), hS o (Z o).time.2⟩ : I o))
      (fun o => (Z o).point) ∅) :
    (C.truncate S hS hB).PointConvergesWithin (fun o => (Z o).time) (fun o => (Z o).point) ∅ := by
  obtain ⟨ht, hc⟩ := (pointConvergesWithin_iff _ _ _ _).1 h
  refine (pointConvergesWithin_iff _ _ _ _).2 ⟨ht, fun a b hab => ?_⟩
  have hab' : Icc a b ⊆ I none ∩ Iio ((Z none).time : ℝ) := fun s hs =>
    ⟨hS none (hab hs).1, (hab hs).2⟩
  obtain ⟨-, -, E, hE, hgood, hvol, hW⟩ := hc a b hab'
  have hmem : ∀ (n : ℕ) (o : Option ℕ) (s : ℝ),
      s ∈ (S o ∩ Iio ((Z o).time : ℝ) ∩ (B ∩ Icc a b)) \ (E n ∩ (B ∩ Icc a b)) ↔
        s ∈ B ∧ s ∈ (I o ∩ Iio ((Z o).time : ℝ) ∩ (A ∩ Icc a b)) \ E n := by
    intro n o s
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨h3, ⟨⟨hS o h1, h2⟩, hB h3, h4⟩, fun hE => h5 ⟨hE, h3, h4⟩⟩
    · rintro ⟨h3, ⟨⟨h1, h2⟩, -, h4⟩, h5⟩
      exact ⟨⟨⟨hdown o s h3 h1, h2⟩, h3, h4⟩, fun hE => h5 hE.1⟩
  refine ⟨fun t ht => absurd ht.1 (notMem_empty t),
    Eventually.of_forall fun _ t ht => absurd ht.1 (notMem_empty t),
    fun n => E n ∩ (B ∩ Icc a b),
    fun n => ⟨(hE n).1.inter (hBm.inter measurableSet_Icc).nullMeasurableSet, inter_subset_right⟩,
    ?_, ?_, ?_⟩
  · filter_upwards [hgood] with n hn
    obtain ⟨-, heq, hsub⟩ := hn
    refine ⟨fun t ht => absurd ht.1.1 (notMem_empty t), ?_, ?_⟩
    · ext s
      refine (hmem n (some n) s).trans ?_
      refine Iff.trans ?_ (hmem n none s).symm
      rw [heq]
    · intro s hs
      obtain ⟨hsB, hs'⟩ := (hmem n none s).1 hs
      have h1 := hsub hs'
      rw [← heq] at hs'
      exact ⟨⟨⟨⟨h1.1.1, hdown _ s hsB hs'.1.1.1⟩, hsB⟩, hsB, hs.1.2.2⟩,
        ⟨⟨⟨h1.2.1, hs.1.1.1⟩, hsB⟩, hsB, hs.1.2.2⟩⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvol (fun _ => zero_le)
      fun n => measure_mono inter_subset_left
  · intro ε hε
    filter_upwards [hW ε hε] with n hn t htn ht0 hct htE
    have htB : t ∈ B ∩ Icc a b := hct.1.2
    exact hn t ⟨hS _ htn.1, htn.2⟩ ⟨hS _ ht0.1, ht0.2⟩
      ⟨⟨hct.1.1.1.1, hB htB.1, htB.2⟩, ⟨hct.2.1.1.1, hB htB.1, htB.2⟩⟩ fun h => htE ⟨h, htB⟩

/-- The parabolic preimage map is strictly monotone. -/
theorem pre_lt_pre_iff (c : ℝ≥0) [NeZero c] (t₀ : ℝ) {s r : ℝ} :
    (s - t₀) / (c : ℝ) ^ 2 < (r - t₀) / (c : ℝ) ^ 2 ↔ s < r := by
  rw [div_lt_div_iff_of_pos_right (sq_scale_pos (c := c)), sub_lt_sub_iff_right]

/-- The parabolic preimage map is monotone. -/
theorem pre_le_pre_iff (c : ℝ≥0) [NeZero c] (t₀ : ℝ) {s r : ℝ} :
    (s - t₀) / (c : ℝ) ^ 2 ≤ (r - t₀) / (c : ℝ) ^ 2 ↔ s ≤ r := by
  rw [div_le_div_iff_of_pos_right (sq_scale_pos (c := c)), sub_le_sub_iff_right]

theorem pre_post (c : ℝ≥0) [NeZero c] (t₀ s : ℝ) :
    ((c : ℝ) ^ 2 * s + t₀ - t₀) / (c : ℝ) ^ 2 = s := by
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (sq_scale_pos (c := c)).ne']

theorem post_pre (c : ℝ≥0) [NeZero c] (t₀ s : ℝ) :
    (c : ℝ) ^ 2 * ((s - t₀) / (c : ℝ) ^ 2) + t₀ = s := by
  rw [mul_div_cancel₀ _ (sq_scale_pos (c := c)).ne', sub_add_cancel]

/-- **The rescaled backward kernel, embedded**: the original embedded backward kernel, pushed
to the rescaled ambient slice. -/
theorem map_rescale_kernel (C : Correspondence.{u, v} F A) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)
    (o : Option ℕ) (y : ((F o).parabolicRescale c t₀).SpaceTime) (t : ℝ)
    (h1 : t ∈ parabolicTimes (I o) c t₀) (h2 : t ≤ (y.time : ℝ))
    (h3 : t ∈ (C.parabolicRescale c t₀).times o) :
    (((F o).parabolicRescale c t₀).kernelProbability ⟨t, h1⟩ y.time h2 y.point).map
        ((C.parabolicRescale c t₀).embedding o ⟨t, h3⟩) =
      (((F o).kernelProbability ⟨(t - t₀) / (c : ℝ) ^ 2, h1⟩ (parabolicPreTime y.time)
          ((pre_le_pre_iff c t₀).2 h2)
          (((F o).parabolicRescaleEquiv c t₀ y.time).symm y.point)).map
        (C.embedding o ⟨(t - t₀) / (c : ℝ) ^ 2, h3⟩)).map
        (ScaledMetric.measurableEquiv c (C.Space ⟨_, C.subset_ambient o h3⟩)) := by
  obtain ⟨T, x⟩ := y
  obtain ⟨x, rfl⟩ := ((F o).parabolicRescaleEquiv c t₀ T).surjective x
  apply Subtype.ext
  simp only [MeasurableEquiv.symm_apply_apply]
  change Measure.map ((C.parabolicRescale c t₀).embedding o ⟨t, h3⟩)
      (((F o).parabolicRescale c t₀).kernel ⟨t, h1⟩ T h2
        ((F o).parabolicRescaleEquiv c t₀ T x)) =
    Measure.map (ScaledMetric.measurableEquiv c _)
      (Measure.map (C.embedding o ⟨(t - t₀) / (c : ℝ) ^ 2, h3⟩)
        ((F o).kernel _ _ ((pre_le_pre_iff c t₀).2 h2) x))
  rw [parabolicRescale_kernel_apply, Measure.map_map
      ((C.parabolicRescale c t₀).measurable_embedding o _) (MeasurableEquiv.measurable _),
    Measure.map_map (MeasurableEquiv.measurable _) (C.measurable_embedding o _)]
  rfl

/-- **Point convergence passes to the parabolic rescaling**: if the original points converge
within `C`, the rescaled points converge within `C.parabolicRescale c t₀`. -/
theorem pointConvergesWithin_parabolicRescale (C : Correspondence.{u, v} F A) (c : ℝ≥0)
    [NeZero c] (t₀ : ℝ) (y : ∀ o, ((F o).parabolicRescale c t₀).SpaceTime)
    (h : C.PointConvergesWithin (fun o => parabolicPreTime (y o).time)
      (fun o => ((F o).parabolicRescaleEquiv c t₀ (y o).time).symm (y o).point) ∅) :
    (C.parabolicRescale c t₀).PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point)
      ∅ := by
  obtain ⟨ht, hc⟩ := (pointConvergesWithin_iff _ _ _ _).1 h
  have hc2 := sq_scale_pos (c := c)
  refine (pointConvergesWithin_iff _ _ _ _).2 ⟨?_, fun a b hab => ?_⟩
  · have := (ht.const_mul ((c : ℝ) ^ 2)).add_const t₀
    simpa only [coe_parabolicPreTime, post_pre] using this
  set pa := (a - t₀) / (c : ℝ) ^ 2
  set pb := (b - t₀) / (c : ℝ) ^ 2
  have hab' : Icc pa pb ⊆ I none ∩ Iio ((parabolicPreTime (y none).time : I none) : ℝ) := by
    intro s hs
    have hs' : (c : ℝ) ^ 2 * s + t₀ ∈ Icc a b := by
      refine ⟨(pre_le_pre_iff c t₀).1 ?_, (pre_le_pre_iff c t₀).1 ?_⟩
      · rw [pre_post]; exact hs.1
      · rw [pre_post]; exact hs.2
    have h1 := hab hs'
    have h2 := h1.1
    have h3 : (c : ℝ) ^ 2 * s + t₀ < ((y none).time : ℝ) := h1.2
    change ((c : ℝ) ^ 2 * s + t₀ - t₀) / (c : ℝ) ^ 2 ∈ I none at h2
    rw [pre_post] at h2
    refine ⟨h2, ?_⟩
    have := (pre_lt_pre_iff c t₀).2 h3
    rw [pre_post] at this
    exact this
  obtain ⟨-, -, E, hE, hgood, hvol, hW⟩ := hc pa pb hab'
  have hmem : ∀ (n : ℕ) (o : Option ℕ) (s : ℝ),
      s ∈ (parabolicTimes (I o) c t₀ ∩ Iio ((y o).time : ℝ) ∩ (parabolicTimes A c t₀ ∩ Icc a b))
          \ parabolicTimes (E n) c t₀ ↔
        (s - t₀) / (c : ℝ) ^ 2 ∈ (I o ∩ Iio ((parabolicPreTime (y o).time : I o) : ℝ) ∩
          (A ∩ Icc pa pb)) \ E n := by
    intro n o s
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Iio, mem_Icc, mem_parabolicTimes,
      coe_parabolicPreTime, pa, pb, pre_lt_pre_iff, pre_le_pre_iff]
  refine ⟨fun t ht => absurd ht.1 (notMem_empty t),
    Eventually.of_forall fun _ t ht => absurd ht.1 (notMem_empty t),
    fun n => parabolicTimes (E n) c t₀, fun n => ⟨nullMeasurableSet_parabolicTimes (hE n).1,
      fun s hs => ⟨((hE n).2 hs).1, (pre_le_pre_iff c t₀).1 ((hE n).2 hs).2.1,
        (pre_le_pre_iff c t₀).1 ((hE n).2 hs).2.2⟩⟩, ?_, ?_, ?_⟩
  · filter_upwards [hgood] with n hn
    obtain ⟨-, heq, hsub⟩ := hn
    refine ⟨fun t ht => absurd ht.1.1 (notMem_empty t), ?_, ?_⟩
    · ext s
      refine (hmem n (some n) s).trans ?_
      refine Iff.trans ?_ (hmem n none s).symm
      rw [heq]
    · intro s hs
      have h1 := hsub ((hmem n none s).1 hs)
      exact ⟨⟨h1.1.1, hs.1.2⟩, ⟨h1.2.1, hs.1.2⟩⟩
  · simp_rw [volume_parabolicTimes]
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((c : ℝ) ^ 2)) hvol
      (Or.inr ENNReal.ofReal_ne_top)
    simpa only [mul_zero] using this
  · intro ε hε
    have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (NeZero.ne c)
    have hε' : 0 < ε / c := ENNReal.div_pos hε.ne' ENNReal.coe_ne_top
    filter_upwards [hW (ε / c) hε'] with n hn t htn ht0 hct htE
    have hIcc : (t - t₀) / (c : ℝ) ^ 2 ∈ Icc pa pb :=
      ⟨(pre_le_pre_iff c t₀).2 hct.1.2.2.1, (pre_le_pre_iff c t₀).2 hct.1.2.2.2⟩
    have hle := hn ((t - t₀) / (c : ℝ) ^ 2) ⟨htn.1, (pre_lt_pre_iff c t₀).2 htn.2⟩
      ⟨ht0.1, (pre_lt_pre_iff c t₀).2 ht0.2⟩
      ⟨⟨hct.1.1, hct.1.2.1, hIcc⟩, ⟨hct.2.1, hct.2.2.1, hIcc⟩⟩ htE
    have key := ProbabilityMeasure.wassersteinOnePrimal_map_dilation
      (ScaledMetric.measurableEquiv c (C.Space ⟨_, C.subset_ambient none hct.2.1⟩))
      (NeZero.ne c) (fun _ _ => rfl)
      (((F (some n)).kernelProbability ⟨(t - t₀) / (c : ℝ) ^ 2, htn.1⟩
          (parabolicPreTime (y (some n)).time)
          ((pre_le_pre_iff c t₀).2 htn.2.le)
          (((F (some n)).parabolicRescaleEquiv c t₀ (y (some n)).time).symm
            (y (some n)).point)).map
        (C.embedding (some n) ⟨(t - t₀) / (c : ℝ) ^ 2, hct.1.1⟩))
      (((F none).kernelProbability ⟨(t - t₀) / (c : ℝ) ^ 2, ht0.1⟩
          (parabolicPreTime (y none).time)
          ((pre_le_pre_iff c t₀).2 ht0.2.le)
          (((F none).parabolicRescaleEquiv c t₀ (y none).time).symm (y none).point)).map
        (C.embedding none ⟨(t - t₀) / (c : ℝ) ^ 2, hct.2.1⟩))
    rw [← map_rescale_kernel C c t₀ (some n) (y (some n)) t htn.1 htn.2.le hct.1.1,
      ← map_rescale_kernel C c t₀ none (y none) t ht0.1 ht0.2.le hct.2.1] at key
    refine (key.trans_le ?_).trans_eq (ENNReal.mul_div_cancel hc0 ENNReal.coe_ne_top)
    gcongr
    exact hle

end RicciFlow.Bamler.Structure.ShiftCorr
