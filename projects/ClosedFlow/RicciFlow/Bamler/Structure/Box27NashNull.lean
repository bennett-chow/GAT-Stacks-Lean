/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27Nash

/-! # The final point: `μ_{∞,-τ}(𝒮*) = 0` and tightness

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a)
(l.5276–5302) at the final point `x_∞` of `Thm_more_general_F_limit` (l.669–670), where
`ν_{x_∞;t} = μ_{∞,t}` (l.646–648).

* `isOpen_smoothSet`: `R*` is open in `𝒳^*` (Bamler II, Theorem 9.21, pinned as
  `thm921_atlas_of_setting_isOpen`; every limit time has a later one).
* `measurableSet_nonsmoothSlice`: hence the non-smooth part of a slice is closed, through the
  continuous slice inclusion (`continuous_sliceInclusion`).
* `final_null`: `μ_{∞,-τ}(𝒮*_{-τ}) = ∫ ν_{y;-τ}(𝒮*_{-τ}) dμ_{∞,-τ/2}(y) = 0` by the reproduction
  formula and the null hypothesis.
* `final_tight`: the proof of `box210IntrinsicTight` with `μ_{∞,-τ}` in place of `ν_{x;s}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure.NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
  (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
  (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)

/-- **`R*` is open** in the limit spacetime (Bamler II, Theorem 9.21). -/
theorem isOpen_smoothSet :
    IsOpen (smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') := by
  obtain ⟨ns, -, ι, -, Q, hcover, -⟩ := thm921_atlas_of_setting_isOpen hS
    hS.ordConnected_times hIn hS.regularPartsCompatible' id strictMono_id
  have ho : IsOpen (⋃ a, range (Q a).lim.toSpaceTime) :=
    isOpen_iUnion fun a => (Q a).lim.isOpen_range_toSpaceTime
  rw [hcover] at ho
  rw [inter_eq_left.2 ?hsub] at ho
  · exact ho
  intro z _
  have hz : (z.time : ℝ) ∈ limitTimes Tinf := L.limit.subset z.time.2
  refine ⟨(z.time : ℝ) / 2, ⟨by linarith [hz.1], ?_⟩, by linarith [hz.1]⟩
  exact (ENNReal.ofReal_le_ofReal (by linarith [hz.1])).trans_lt hz.2

/-- Every limit time is a left-accumulation time. -/
theorem isLeftAccumulationTime_times {s : ℝ} (hs : s ∈ L.limit.times) :
    IsLeftAccumulationTime L.limit.times s := by
  have hs' : s ∈ limitTimes Tinf := L.limit.subset hs
  obtain ⟨r, hr, hrs⟩ := limitTimes_leftOpen Tinf s hs'
  refine isLeftAccumulationTime_of_Ioo_subset hrs fun u hu => ?_
  exact L.fullyDefined ((limitTimes_ordConnected Tinf).out hr hs' ⟨hu.1.le, hu.2.le⟩)

/-- **The non-smooth part of a slice is measurable** (closed, as `R*` is open). -/
theorem measurableSet_nonsmoothSlice (s : ℝ) (hs : s ∈ L.limit.times) :
    MeasurableSet {y : L.flow.Slice ⟨s, hs⟩ | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} :=
  ((L.isOpen_smoothSet hS hIn).preimage
    (L.flow.continuous_sliceInclusion ⟨s, hs⟩
      (L.isLeftAccumulationTime_times hs))).measurableSet.compl

/-- **`μ_{∞,-τ}(𝒮*_{-τ}) = 0`** under the null hypothesis, by the reproduction formula from
`-τ/2`. -/
theorem final_null
    (hnull : ∀ (t : L.limit.times) (x : L.flow.Slice t) (s : ℝ) (hs : s ∈ L.limit.times)
      (hst : s < (t : ℝ)),
      L.flow.kernel ⟨s, hs⟩ t hst.le x
        {y | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    (τ : ℝ) (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times) :
    (L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice ⟨-τ, h.2.1⟩))
      {y | (⟨⟨-τ, h.2.1⟩, y⟩ : L.flow.SpaceTime) ∉
        smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 := by
  have hlt : -τ < -(τ / 2) := by linarith [h.1]
  have hle : (⟨-τ, h.2.1⟩ : L.limit.times) ≤ ⟨-(τ / 2), h.2.2⟩ := hlt.le
  have hk : ∀ x, L.flow.kernel ⟨-τ, h.2.1⟩ ⟨-(τ / 2), h.2.2⟩ hle x
      {y | (⟨⟨-τ, h.2.1⟩, y⟩ : L.flow.SpaceTime) ∉
        smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 :=
    fun x => hnull ⟨-(τ / 2), h.2.2⟩ x (-τ) h.2.1 hlt
  rw [L.limit.conjugate.reproduction _ _ hle, Measure.bind_apply
    (L.measurableSet_nonsmoothSlice hS hIn _ h.2.1)
    (ProbabilityTheory.Kernel.measurable _).aemeasurable]
  simp only [hk, lintegral_zero]

/-- **Tightness at the final point**: for every `ε > 0` some compact `G ⊆ R_{-τ} ∩ R*_{-τ}` has
`μ_{∞,-τ}|_{R_{-τ}}(Gᶜ) ≤ ε` (the proof of `box210IntrinsicTight`). -/
theorem final_tight
    (hnull : ∀ (t : L.limit.times) (x : L.flow.Slice t) (s : ℝ) (hs : s ∈ L.limit.times)
      (hst : s < (t : ℝ)),
      L.flow.kernel ⟨s, hs⟩ t hst.le x
        {y | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    (τ : ℝ) (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times) (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Set (L.flow.Slice ⟨-τ, h.2.1⟩), IsCompact G ∧
      G ⊆ regularSlice L.flow ⟨-τ, h.2.1⟩ ∧
      (∀ y ∈ G, (⟨⟨-τ, h.2.1⟩, y⟩ : L.flow.SpaceTime) ∈
        smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') ∧
      L.finalBaseMeasure τ h Gᶜ ≤ ENNReal.ofReal ε := by
  set ν := (L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice ⟨-τ, h.2.1⟩))
    with hν
  set N : Set (L.flow.Slice ⟨-τ, h.2.1⟩) :=
    {y | (⟨⟨-τ, h.2.1⟩, y⟩ : L.flow.SpaceTime) ∉
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} with hNdef
  have hN0 : ν N = 0 := L.final_null hS hIn hnull τ h
  have hNm : MeasurableSet N := L.measurableSet_nonsmoothSlice hS hIn _ h.2.1
  have hε' : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  obtain ⟨G, hGN, hGc, hGμ⟩ :=
    hNm.compl.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top ν _) hε'
  have hGs : ∀ y ∈ G, (⟨⟨-τ, h.2.1⟩, y⟩ : L.flow.SpaceTime) ∈
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible' := by
    intro y hy
    by_contra hc
    exact hGN hy hc
  refine ⟨G, hGc, fun y hy => ?_, hGs, ?_⟩
  · exact (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
      hS.regularPartsCompatible' _ (hGs y hy)
      ⟨-(τ / 2), L.limit.subset h.2.2, by simp; linarith [h.1]⟩).1
  · calc L.finalBaseMeasure τ h Gᶜ ≤ ν Gᶜ := Measure.restrict_le_self _
      _ ≤ ν (N ∪ Nᶜ \ G) := measure_mono fun y hy => by
          by_cases hy' : y ∈ N
          · exact Or.inl hy'
          · exact Or.inr ⟨hy', hy⟩
      _ ≤ ν N + ν (Nᶜ \ G) := measure_union_le _ _
      _ ≤ ENNReal.ofReal ε := by rw [hN0, zero_add]; exact hGμ.le

end RicciFlow.Bamler.Structure.NoncollapsedRFLimit
