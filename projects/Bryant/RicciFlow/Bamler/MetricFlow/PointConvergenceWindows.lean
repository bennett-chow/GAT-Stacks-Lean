/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointRepresentation
import RicciFlow.Bamler.MetricFlow.KernelComparison
import RicciFlow.Bamler.MetricFlow.ParabolicTopology
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
/-! # Compact-window transfer of point convergence
Point convergence supplies good backward-kernel estimates on each compact
window. Changing the limit point costs its backward-kernel transport at the
upper endpoint. A neighborhood of a target point therefore gives uniform
window budgets for every convergent source row. Conversely, vanishing budgets
on cofinal windows assemble into point convergence in the same correspondence.
The retained times and actual exceptional sets are preserved throughout.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

/-- Point convergence gives every positive compact-window error eventually. -/
theorem eventually_kernelWindowGood_of_pointConvergesWithin
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (t : Option ℕ → ℝ) (ht : ∀ o, t o ∈ (P o).times)
    (xs : ∀ o, (P o).flow.Slice ⟨t o, ht o⟩)
    (h : C.PointConvergesWithin (fun o => ⟨t o, ht o⟩) xs J)
    {a b : ℝ} (hW : Icc a b ⊆ (P none).times ∩ Iio (t none))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ k in atTop, KernelWindowGood C J t ht (xs none) (Icc a b) ε k (xs (some k)) := by
  obtain ⟨htlim, hconv⟩ := (C.pointConvergesWithin_iff _ _ _).mp h
  by_cases hab : a ≤ b
  · have hb : b < t none := (hW ⟨hab, le_rfl⟩).2
    obtain ⟨_, _, E, hE, hgood, hvol, hcost⟩ := hconv a b hW
    filter_upwards [htlim.eventually (lt_mem_nhds hb), hgood,
      hvol.eventually (ge_mem_nhds hε), hcost ε hε] with k hbk hg hv hw
    refine ⟨E k, (hE k).1, fun s hs => ((hE k).2 hs).1, hv, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      exact hs.2.trans_lt hbk
    · intro s hs hsI
      have hh := hg.1 ⟨hs, hsI, (hW hs.2).2⟩
      exact ⟨hh.1.1.1, hh.1.2.1, hh.2⟩
    · intro s hsW hsA hsE
      constructor
      · intro hsI
        have hh : s ∈ (((P (some k)).times ∩ Iio (t (some k))) ∩
            (A ∩ Icc a b)) \ E k := ⟨⟨⟨hsI, hsW.2.trans_lt hbk⟩, hsA, hsW⟩, hsE⟩
        have hh' := hg.2.1 ▸ hh
        exact hh'.1.1.1
      · intro hsI
        have hh : s ∈ (((P none).times ∩ Iio (t none)) ∩
            (A ∩ Icc a b)) \ E k := ⟨⟨⟨hsI, (hW hsW).2⟩, hsA, hsW⟩, hsE⟩
        have hh' := hg.2.1.symm ▸ hh
        exact hh'.1.1.1
    · intro s hsW hsA hsE hsI
      have hh := hg.2.2 ⟨⟨⟨hsI, (hW hsW).2⟩, hsA, hsW⟩, hsE⟩
      exact ⟨hh.1.1, hh.2.1⟩
    · intro s hc _hsn _hs0 hsW hsE
      exact hw s ⟨C.subset_domain _ hc.1, hsW.2.trans_lt hbk⟩
        ⟨C.subset_domain _ hc.2, (hW hsW).2⟩
        ⟨⟨hc.1, C.subset_ambient _ hc.1, hsW⟩,
          ⟨hc.2, C.subset_ambient _ hc.2, hsW⟩⟩ hsE
  · have he : Icc a b = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
    refine Eventually.of_forall fun k => ?_
    refine ⟨∅, nullMeasurableSet_empty, empty_subset _, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [he]

/-- Changing the limit point adds its transport distance at the upper endpoint. -/
theorem KernelWindowGood.changeLimit
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    {t : Option ℕ → ℝ} {ht : ∀ o, t o ∈ (P o).times}
    {x : (P none).flow.Slice ⟨t none, ht none⟩} {a : ℝ} (b : (P none).times)
    {ε : ℝ≥0∞} {k : ℕ} {y : (P (some k)).flow.Slice ⟨t (some k), ht (some k)⟩}
    (h : KernelWindowGood C J t ht x (Icc a (b : ℝ)) ε k y)
    (hb : (b : ℝ) ≤ t none) (T : (P none).times) (hT : b ≤ T)
    (z : (P none).flow.Slice T) :
    let t' : Option ℕ → ℝ := fun o => o.elim (T : ℝ) (fun n => t (some n))
    let ht' : ∀ o, t' o ∈ (P o).times := by
      intro o
      cases o with
      | none => exact T.2
      | some n => exact ht (some n)
    KernelWindowGood C J t' ht' z (Icc a (b : ℝ))
      (ε + wassersteinOnePrimal ((P none).flow.kernelProbability b ⟨t none, ht none⟩ hb x)
        ((P none).flow.kernelProbability b T hT z)) k y := by
  intro t' ht'
  obtain ⟨E, hEm, hEA, hvol, hbefore, hret, hiff, hcom, hcost⟩ := h
  refine ⟨E, hEm, hEA, hvol.trans (le_self_add), hbefore, hret, hiff, hcom, ?_⟩
  intro s hc hsn hs0 hsW hsE
  have hsold : s ≤ t none := hsW.2.trans hb
  have htri := wassersteinOnePrimal_map_triangle
    ((P (some k)).flow.kernelProbability ⟨s, C.subset_domain _ hc.1⟩
      ⟨t (some k), ht (some k)⟩ hsn y)
    ((P none).flow.kernelProbability ⟨s, C.subset_domain _ hc.2⟩
      ⟨t none, ht none⟩ hsold x)
    ((P none).flow.kernelProbability ⟨s, C.subset_domain _ hc.2⟩ T hs0 z)
    (C.isometry_embedding (some k) ⟨s, hc.1⟩)
    (C.isometry_embedding none ⟨s, hc.2⟩)
    (C.isometry_embedding none ⟨s, hc.2⟩)
  apply htri.trans
  apply add_le_add (hcost s hc hsn hsold hsW hsE)
  rw [wassersteinOnePrimal_map_eq_of_complete_source _ _
    (C.isometry_embedding none ⟨s, hc.2⟩)]
  exact (P none).flow.wassersteinOnePrimal_kernel_mono_of_terminal_times
    ⟨s, C.subset_domain _ hc.2⟩ b ⟨t none, ht none⟩ T hsW.2 hb hT x z

/-- A neighborhood of the target transfers every convergent source row with a uniform budget. -/
theorem exists_nhds_eventually_kernelWindowGood
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (z : (P none).flow.SpaceTime) (a : ℝ) (b : (P none).times)
    (hb : (b : ℝ) < z.time) (hW : Icc a (b : ℝ) ⊆ (P none).times)
    (r : ℝ≥0) (hr : 0 < r) :
    ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∀ ys : ∀ k, (P (some k)).flow.SpaceTime,
      let W := SmoothConvergence.extend w ys
      let Z := SmoothConvergence.extend z ys
      C.PointConvergesWithin (fun o => (W o).time) (fun o => (W o).point) J →
      ∀ᶠ k in atTop,
        KernelWindowGood C J (fun o => (Z o).time) (fun o => (Z o).time.2) z.point
          (Icc a (b : ℝ)) (2 * (r : ℝ≥0∞)) k (ys k).point := by
  let ν := (P none).flow.kernelProbability b z.time hb.le z.point
  let V := (P none).flow.pastKernelBall b ν r
  have hzV : z ∈ V := ⟨hb, by simpa only [ν, wassersteinOnePrimal_self] using
    (show (0 : ℝ≥0∞) < r from ENNReal.coe_pos.mpr hr)⟩
  refine ⟨V, ((P none).flow.isOpen_pastKernelBall b ν r).mem_nhds hzV, ?_⟩
  intro w hw ys W Z hy
  obtain ⟨hbw, hclose⟩ := hw
  have hWw : Icc a (b : ℝ) ⊆ (P none).times ∩ Iio (w.time : ℝ) :=
    fun s hs => ⟨hW hs, hs.2.trans_lt hbw⟩
  have hgood := eventually_kernelWindowGood_of_pointConvergesWithin C
    (fun o => (W o).time) (fun o => (W o).time.2) (fun o => (W o).point) hy hWw
    (show (0 : ℝ≥0∞) < r from ENNReal.coe_pos.mpr hr)
  filter_upwards [hgood] with k hk
  have hh := hk.changeLimit b hbw.le z.time hb.le z.point
  have hbudget : (r : ℝ≥0∞) +
      wassersteinOnePrimal ((P none).flow.kernelProbability b w.time hbw.le w.point)
        ((P none).flow.kernelProbability b z.time hb.le z.point) ≤ 2 * (r : ℝ≥0∞) := by
    rw [two_mul]
    apply add_le_add le_rfl
    rw [wassersteinOnePrimal_comm]
    exact hclose.le
  obtain ⟨E, hEm, hEA, hv, hbefore, hret, hiff, hcom, hc⟩ := hh
  exact ⟨E, hEm, hEA, hv.trans hbudget, hbefore, hret, hiff, hcom,
    fun s hs hsn hs0 hsW hsE => (hc s hs hsn hs0 hsW hsE).trans hbudget⟩

/-- Errors tending to zero on windows eventually containing every compact interval
of the limit open past imply point convergence in the same correspondence. -/
theorem pointConvergesWithin_of_eventually_kernelWindowGood
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (t : Option ℕ → ℝ) (ht : ∀ o, t o ∈ (P o).times)
    (xs : ∀ o, (P o).flow.Slice ⟨t o, ht o⟩)
    (htlim : Tendsto (fun k => t (some k)) atTop (𝓝 (t none)))
    (W : ℕ → Set ℝ)
    (hW : ∀ a b : ℝ, Icc a b ⊆ (P none).times ∩ Iio (t none) →
      ∀ᶠ k in atTop, Icc a b ⊆ W k)
    (ε : ℕ → ℝ≥0∞) (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ k in atTop, KernelWindowGood C J t ht (xs none) (W k) (ε k)
      k (xs (some k))) :
    C.PointConvergesWithin (fun o => ⟨t o, ht o⟩) xs J := by
  apply (C.pointConvergesWithin_iff _ _ _).mpr
  refine ⟨htlim, fun a b hab => ?_⟩
  apply conjugateFlowConvergesWithin_iff_defect.mpr
  refine ⟨fun s hs => hab hs.2, ?_, ?_⟩
  · filter_upwards [hgood, hW a b hab] with k hk hw s hs
    obtain ⟨E, hEm, hEA, hv, hb, hret, hiff, hcom, hc⟩ := hk
    exact ⟨(hret s ⟨hs.1, hw hs.2⟩ (hab hs.2).1).1, hb (hw hs.2)⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [hgood, hW a b hab] with k hk hw
    exact conjugateFlowDefect_le_of_kernelWindowGood xs hk hw
      (fun s hs => (hab hs).2)
end Bamler.MetricFlowPair
