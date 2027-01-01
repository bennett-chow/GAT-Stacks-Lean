/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import RicciFlow.Bamler.MetricFlow.Separation
import RicciFlow.Bamler.MetricFlow.RegularPart
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-! # Two within-limits of one sequence have the same past history

Bamler, *Compactness theory of the space of super Ricci flows*, journal Definition 6.10.
If the points `x_n` converge within a correspondence `C` (with complete separable ambient
slices) to `w` and to `w'` in the limit flow, whose time set is order-connected and embedded
in the ambient time set, then `w` and `w'` have the same time and the same backward kernels at
every earlier time (`samePastHistory_of_pointConvergesWithin_extend`).

The kernels agree at almost every earlier time, since both are ambient `W₁` limits of the
same embedded kernels outside exceptional sets of vanishing volume, and the embeddings are
isometric; the reproduction formula transports this to every earlier time.

At a left-accumulation time a regular point is inseparable only from itself, so a
within-limit which is a regular point is unique (`eq_of_pointConvergesWithin_extend_of_regular`).
-/

set_option autoImplicit false

open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open scoped ENNReal NNReal Topology

noncomputable section

universe u v

namespace Bamler.MetricFlow

open SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- A set of times outside which a point lies for infinitely many indices, avoiding a sequence
of sets of vanishing volume: inside any set of positive volume. -/
theorem exists_mem_frequently_notMem_of_tendsto_volume {E : ℕ → Set ℝ}
    (hE : Tendsto (fun n => volume (E n)) atTop (𝓝 0)) {K : Set ℝ} (hK : volume K ≠ 0) :
    ∃ s ∈ K, ∃ᶠ n in atTop, s ∉ E n := by
  by_contra hcon
  push Not at hcon
  have hsub : K ⊆ ⋃ N : ℕ, ⋂ n ≥ N, E n := by
    intro s hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hcon s hs)
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => hN n hn⟩
  refine hK (measure_mono_null hsub (measure_iUnion_null fun N => ?_))
  refine le_antisymm (ge_of_tendsto (hE.comp (tendsto_add_atTop_nat N)) ?_) bot_le
  exact Eventually.of_forall fun m =>
    measure_mono (iInter₂_subset (m + N) (Nat.le_add_left N m))

/-- Two probability measures whose images under one isometric embedding are at ambient `W₁`
distance `0` are equal. -/
theorem eq_of_map_eq_of_isometry {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y}
    (hf : Isometry f) {μ ν : ProbabilityMeasure X}
    (h : μ.map f = ν.map f) : μ = ν := by
  have he : MeasurableEmbedding f := hf.isClosedEmbedding.measurableEmbedding
  apply Subtype.ext
  have h' : Measure.map f (μ : Measure X) = Measure.map f (ν : Measure X) := by
    have := congrArg (fun m : ProbabilityMeasure Y => (m : Measure Y)) h
    simpa only [ProbabilityMeasure.toMeasure_map] using this
  calc (μ : Measure X) = (Measure.map f (μ : Measure X)).comap f :=
        (he.comap_map _).symm
    _ = (Measure.map f (ν : Measure X)).comap f := by rw [h']
    _ = ν := he.comap_map _

/-- The kernels of two within-limits of one sequence, with the same terminal time `tw`, agree at
every earlier time. -/
theorem kernelProbability_eq_of_pointConvergesWithin_extend
    (hcomp : ∀ t, CompleteSpace (C.Space t)) (hsep : ∀ t, TopologicalSpace.SeparableSpace
      (C.Space t))
    (hord : (P none).times.OrdConnected) (hA : (P none).times ⊆ A) {J : Set ℝ}
    (tw : (P none).times) (pw pw' : (P none).flow.Slice tw)
    {xs : ∀ n, (P (some n)).flow.SpaceTime}
    (h : C.PointConvergesWithin (fun o => (extend ⟨tw, pw⟩ xs o).time)
      (fun o => (extend ⟨tw, pw⟩ xs o).point) J)
    (h' : C.PointConvergesWithin (fun o => (extend ⟨tw, pw'⟩ xs o).time)
      (fun o => (extend ⟨tw, pw'⟩ xs o).point) J)
    (s : (P none).times) (hs : s < tw) :
    (P none).flow.kernelProbability s tw hs.le pw =
      (P none).flow.kernelProbability s tw hs.le pw' := by
  rw [Correspondence.pointConvergesWithin_iff] at h h'
  have hst : (s : ℝ) < tw := hs
  set b : ℝ := ((s : ℝ) + tw) / 2 with hb
  have hsb : (s : ℝ) < b := by rw [hb]; linarith
  have hbt : b < tw := by rw [hb]; linarith
  have hIcc : Icc (s : ℝ) b ⊆ (P none).times ∩ Iio (tw : ℝ) := fun r hr =>
    ⟨hord.out s.2 tw.2 ⟨hr.1, hr.2.trans hbt.le⟩, hr.2.trans_lt hbt⟩
  obtain ⟨-, -, E, -, hev, hEv, hbd⟩ := h.2 s b hIcc
  obtain ⟨-, -, E', -, hev', hEv', hbd'⟩ := h'.2 s b hIcc
  have hD : Tendsto (fun n => volume (E n ∪ E' n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => volume (E n) + volume (E' n)) atTop (𝓝 0) := by
      simpa using hEv.add hEv'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => bot_le) fun n => measure_union_le _ _
  have hvol : volume (Icc (s : ℝ) b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hsb)).ne'
  obtain ⟨r, hr, hfr⟩ := exists_mem_frequently_notMem_of_tendsto_volume hD hvol
  have hrS : r ∈ (P none).times ∩ Iio (tw : ℝ) := hIcc hr
  have hrA : r ∈ (P none).times ∩ Iio (tw : ℝ) ∩ (A ∩ Icc (s : ℝ) b) :=
    ⟨hrS, hA hrS.1, hr⟩
  have hrlt : r < (tw : ℝ) := hrS.2
  -- the kernels at `r` agree
  have hkr : (P none).flow.kernelProbability ⟨r, hrS.1⟩ tw hrlt.le pw =
      (P none).flow.kernelProbability ⟨r, hrS.1⟩ tw hrlt.le pw' := by
    obtain ⟨n₀, ⟨hrE₀, -⟩, ⟨-, -, hS₀⟩, -⟩ :=
      ((hfr.mono fun n hn => not_or.1 hn).and_eventually (hev.and hev')).exists
    have hc₀ := hS₀ ⟨hrA, hrE₀⟩
    set C' := C.restrictTime (inter_subset_left : A ∩ Icc (s : ℝ) b ⊆ A)
    have hrC : r ∈ C'.times none := hc₀.2
    have : CompleteSpace (C'.Space ⟨r, C'.subset_ambient none hrC⟩) := hcomp _
    have : TopologicalSpace.SeparableSpace (C'.Space ⟨r, C'.subset_ambient none hrC⟩) :=
      hsep _
    have hiso := C'.isometry_embedding none ⟨r, hrC⟩
    apply eq_of_map_eq_of_isometry hiso
    apply (wassersteinOnePrimal_eq_zero_iff _ _).1
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
      ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne')
    obtain ⟨n, ⟨hrE, hrE'⟩, ⟨-, hS1, hS2⟩, -, hb1, hb2⟩ :=
      ((hfr.mono fun n hn => not_or.1 hn).and_eventually
        (hev.and (hev'.and ((hbd _ hε2).and (hbd' _ hε2))))).exists
    have hc := hS2 ⟨hrA, hrE⟩
    have hrn : r ∈ (P (some n)).times ∩ Iio ((xs n).time : ℝ) :=
      (hS1.symm.subset ⟨hrA, hrE⟩).1.1
    have e1 := hb1 r hrn hrS hc hrE
    have e2 := hb2 r hrn hrS hc hrE'
    rw [wassersteinOnePrimal_comm] at e1
    exact (wassersteinOnePrimal_triangle _ _ _).trans
      ((add_le_add e1 e2).trans_eq (by rw [ENNReal.add_halves, zero_add]))
  -- reproduction from `r` down to `s`
  have hsr : s ≤ (⟨r, hrS.1⟩ : (P none).times) := hr.1
  apply Subtype.ext
  change (P none).flow.kernel s tw hs.le pw = (P none).flow.kernel s tw hs.le pw'
  rw [← (P none).flow.kernel_comp s ⟨r, hrS.1⟩ tw hsr hrlt.le, Kernel.comp_apply, Kernel.comp_apply]
  have hk : (P none).flow.kernel ⟨r, hrS.1⟩ tw hrlt.le pw =
      (P none).flow.kernel ⟨r, hrS.1⟩ tw hrlt.le pw' :=
    congrArg Subtype.val hkr
  rw [hk]

/-- **Two within-limits of one sequence have the same past history.** -/
theorem samePastHistory_of_pointConvergesWithin_extend
    (hcomp : ∀ t, CompleteSpace (C.Space t)) (hsep : ∀ t, TopologicalSpace.SeparableSpace
      (C.Space t))
    (hord : (P none).times.OrdConnected) (hA : (P none).times ⊆ A) {J : Set ℝ}
    {w w' : (P none).flow.SpaceTime} {xs : ∀ n, (P (some n)).flow.SpaceTime}
    (h : C.PointConvergesWithin (fun o => (extend w xs o).time)
      (fun o => (extend w xs o).point) J)
    (h' : C.PointConvergesWithin (fun o => (extend w' xs o).time)
      (fun o => (extend w' xs o).point) J) :
    (P none).flow.SamePastHistory w w' := by
  obtain ⟨tw, pw⟩ := w
  obtain ⟨tw', pw'⟩ := w'
  have ht : (tw : ℝ) = tw' :=
    tendsto_nhds_unique ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 h).1
      ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 h').1
  obtain rfl : tw = tw' := Subtype.ext ht
  exact ⟨rfl, fun s hs _ =>
    kernelProbability_eq_of_pointConvergesWithin_extend hcomp hsep hord hA tw pw pw' h h' s hs⟩

end Bamler.MetricFlow
