/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastBaseChangeTransportChildren
import RicciFlow.Bamler.Structure.CentredBaseRowTransportChildren
import RicciFlow.Bamler.MetricFlow.PairVaryingTimewiseLimit

/-!
# Child 1 of (a′): shift, transport and top-time absorption

`shiftTransportTop` proves `ShiftTransportTopStatement`. On a window `[a, c]` with `c < τ` every
time unshifts into the limit domain, and the argument of
`RowTransport.convergesWithinOnCompacts_shift_transport` applies verbatim
(`window_converges`). A window `[a, b]` with `b ≤ τ` is absorbed: a comparison on
`[a, min b (τ - δ²)]` of radius `r < δ` is lifted to the ambient extension
(`AdmissibleComparison.extendAmbientRestrict`) and then to `[a, b]` by declaring the new times
exceptional (`enlargeWindow`), with radius `δ + r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.Correspondence
open scoped ENNReal NNReal Topology
universe u

namespace RicciFlow.Bamler.Structure

namespace TopAbsorb

open RowTransport

/-- Enlarge the window of a comparison in a time restriction, declaring the new window times
exceptional. The couplings are the original ones. -/
def enlargeWindow {ι : Type*} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J J' : Set ℝ} {r R : ℝ}
    {W W' : Set ℝ} (hW : W ⊆ A) (hW' : W' ⊆ A) (hWW : W ⊆ W') (hJ : J' ⊆ J)
    (D : (C.restrictTime hW).AdmissibleComparison i j μ ν J r)
    (hnew : NullMeasurableSet (W' \ W) volume) (hrR : r ≤ R)
    (hvol : volume (W' \ W) + volume D.exceptional ≤ ENNReal.ofReal (R ^ 2)) :
    (C.restrictTime hW').AdmissibleComparison i j μ ν J' R where
  positive := D.positive.trans_le hrR
  exceptional := (W' \ W) ∪ D.exceptional
  measurable_exceptional := hnew.union D.measurable_exceptional
  exceptional_subset := union_subset sdiff_subset (D.exceptional_subset.trans hWW)
  retained t ht := by
    have h := D.retained (hJ ht)
    exact ⟨hWW h.1, fun hn => hn.elim (fun hn => hn.2 h.1) h.2⟩
  defined t ht := by
    have hb : t ∈ W := by
      by_contra hn
      exact ht.2 (Or.inl ⟨ht.1, hn⟩)
    have hg : t ∈ W \ D.exceptional := ⟨hb, fun hn => ht.2 (Or.inr hn)⟩
    exact ⟨⟨(D.defined hg).1.1, ht.1⟩, ⟨(D.defined hg).2.1, ht.1⟩⟩
  coupling t := D.coupling ⟨t, by
    by_contra hn
    exact t.2.2 (Or.inl ⟨t.2.1, hn⟩), fun hn => t.2.2 (Or.inr hn)⟩
  isCoupling t := D.isCoupling ⟨t, by
    by_contra hn
    exact t.2.2 (Or.inl ⟨t.2.1, hn⟩), fun hn => t.2.2 (Or.inr hn)⟩
  volume_le := (measure_union_le _ _).trans hvol
  kernel_cost_le s t hst := (D.kernel_cost_le
    ⟨s, by
      by_contra hn
      exact s.2.2 (Or.inl ⟨s.2.1, hn⟩), fun hn => s.2.2 (Or.inr hn)⟩
    ⟨t, by
      by_contra hn
      exact t.2.2 (Or.inl ⟨t.2.1, hn⟩), fun hn => t.2.2 (Or.inr hn)⟩
    hst).trans (ENNReal.ofReal_le_ofReal hrR)

/-- The argument of `convergesWithinOnCompacts_shift_transport` on one window whose times all
unshift into the limit domain. -/
theorem window_converges {I K : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A}
    (hC : ConvergesWithinOnCompacts P C ∅) (t₀ : ℝ) (G : ∀ o, MetricFlowPair.{u} (K o))
    (e : ∀ o, AEIsometry (G o) ((P o).parabolicRescale 1 t₀))
    (hKn : ∀ n, ∀ t ∈ K none, t - t₀ ∈ I (some n) → t ∈ K (some n))
    (a b : ℝ) (hab : Icc a b ⊆ K none) (hK : ∀ t ∈ Icc a b, t - t₀ ∈ I none) :
    volume (Icc a b \ parabolicTimes A 1 t₀) = 0 ∧
      (∀ᶠ n in atTop, Icc a b ⊆ K (some n)) ∧
      Tendsto (fun n => (((C.parabolicRescale 1 t₀).transportAEFlowIsometry
        fun o => (e o).toAEFlowIsometry).restrictTime
          (inter_subset_left : parabolicTimes A 1 t₀ ∩ Icc a b ⊆ parabolicTimes A 1 t₀)
          ).fDistanceWithin (some n) none (G (some n)).conjugate (G none).conjugate ∅)
        atTop (𝓝 0) := by
  have hab' : Icc (a - t₀) (b - t₀) ⊆ I none := fun s hs => by
    have h := hK (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [add_sub_cancel_right] at h
  obtain ⟨hnull, hev, hlim⟩ := hC (a - t₀) (b - t₀) hab'
  have hW : parabolicTimes A 1 t₀ ∩ Icc a b =
      parabolicTimes (A ∩ Icc (a - t₀) (b - t₀)) 1 t₀ := by
    ext s
    simp only [mem_inter_iff, mem_parabolicTimes_one_iff, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null (t := parabolicTimes (Icc (a - t₀) (b - t₀) \ A) 1 t₀)
      (fun s hs => ?_) (volume_parabolicTimes_eq_zero hnull)
    rw [mem_parabolicTimes_one_iff]
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      fun h => hs.2 (mem_parabolicTimes_one_iff.mpr h)⟩
  · filter_upwards [hev] with n hn
    exact fun s hs => hKn n s (hab hs) (hn.1 (show s - t₀ ∈ Icc (a - t₀) (b - t₀) from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun n => ?_
    simp only [empty_inter]
    calc _ ≤ _ := MetricFlow.Correspondence.fDistanceWithin_restrictTime_transportAEFlowIsometry_le
            (C.parabolicRescale 1 t₀) (fun o => (e o).toAEFlowIsometry)
            (inter_subset_left : parabolicTimes A 1 t₀ ∩ Icc a b ⊆ parabolicTimes A 1 t₀)
            (some n) none ((P (some n)).parabolicRescale 1 t₀).conjugate
            ((P none).parabolicRescale 1 t₀).conjugate (G (some n)).conjugate (G none).conjugate
            (aeIsometry_mapConjugateHeatFlow (e (some n)))
            (aeIsometry_mapConjugateHeatFlow (e none))
      _ = _ := fDistanceWithin_restrictTime_congr (C.parabolicRescale 1 t₀)
            (inter_subset_left : parabolicTimes A 1 t₀ ∩ Icc a b ⊆ parabolicTimes A 1 t₀)
            (parabolicTimes_mono (inter_subset_left : A ∩ Icc (a - t₀) (b - t₀) ⊆ A)) hW
            (some n) none _ _ ∅
      _ = ((1 : ℝ≥0) : ℝ≥0∞) * _ := MetricFlow.Correspondence.fDistanceWithin_parabolicRescale 1 t₀
            (C := C.restrictTime (inter_subset_left : A ∩ Icc (a - t₀) (b - t₀) ⊆ A))
            (i := some n) (j := none) (μ := (P (some n)).conjugate) (ν := (P none).conjugate)
            (J := ∅)
      _ = _ := by rw [ENNReal.coe_one, one_mul]

end TopAbsorb

open TopAbsorb RowTransport

/-- **Child 1 of (a′)**: shift and transport of an `𝔽`-convergence on compacts, with top-time
absorption. -/
theorem shiftTransportTop : ShiftTransportTopStatement.{u} := by
  intro I K P A C hC t₀ τ G e B hAB hBm hKτ hKI hKn hτ hord a b hab
  have hS := fun (c : ℝ) (hcb : c ≤ b) (hcτ : c < τ) =>
    window_converges hC t₀ G e hKn a c (fun s hs => hab ⟨hs.1, hs.2.trans hcb⟩)
      (fun s hs => hKI s (hab ⟨hs.1, hs.2.trans hcb⟩) (lt_of_le_of_lt hs.2 hcτ))
  have hgap : ∀ η : ℝ, 0 < η →
      volume (Icc a b \ Icc a (min b (τ - η))) ≤ ENNReal.ofReal η := by
    intro η hη
    by_cases hab' : a ≤ b
    · have hbτ : b ≤ τ := hKτ b (hab ⟨hab', le_rfl⟩)
      calc volume (Icc a b \ Icc a (min b (τ - η)))
          ≤ volume (Ioc (min b (τ - η)) b) := by
            refine measure_mono fun s hs => ⟨?_, hs.1.2⟩
            by_contra hlt
            exact hs.2 ⟨hs.1.1, not_lt.mp hlt⟩
        _ = ENNReal.ofReal (b - min b (τ - η)) := Real.volume_Ioc
        _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by
            have : b - η ≤ min b (τ - η) := le_min (by linarith) (by linarith)
            linarith)
    · rw [Icc_eq_empty hab', empty_sdiff, measure_empty]
      exact bot_le
  have hcb : ∀ η : ℝ, min b (τ - η) ≤ b := fun _ => min_le_left _ _
  have hcτ : ∀ η : ℝ, 0 < η → min b (τ - η) < τ := fun η hη =>
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsplit : ∀ η : ℝ, 0 < η →
      volume (Icc a (min b (τ - η)) \ parabolicTimes A 1 t₀) = 0 →
      volume (Icc a b \ B) ≤ ENNReal.ofReal η := by
    intro η hη h1
    calc volume (Icc a b \ B)
        ≤ volume ((Icc a (min b (τ - η)) \ parabolicTimes A 1 t₀) ∪
            (Icc a b \ Icc a (min b (τ - η)))) := by
          refine measure_mono fun s hs => ?_
          by_cases hsc : s ∈ Icc a (min b (τ - η))
          · exact Or.inl ⟨hsc, fun h => hs.2 (hAB h)⟩
          · exact Or.inr ⟨hs.1, hsc⟩
      _ ≤ _ := measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal η := add_le_add h1.le (hgap η hη)
      _ = _ := zero_add _
  refine ⟨?_, ?_, ?_⟩
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hε' : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    exact hsplit ε hε' (hS _ (hcb ε) (hcτ ε hε')).1
  · have hev : ∀ᶠ n in atTop, Icc a b ⊆ K (some n) := by
      by_cases hab' : a ≤ b
      swap
      · refine Eventually.of_forall fun n s hs => ?_
        exact absurd ((mem_Icc.mp hs).1.trans (mem_Icc.mp hs).2) hab'
      have hbτ : b ≤ τ := hKτ b (hab ⟨hab', le_rfl⟩)
      by_cases hb : b < τ
      · exact (hS b le_rfl hb).2.1
      by_cases ha : a < τ
      · filter_upwards [(hS a hab' ha).2.1] with n hn
        intro s hs
        exact (hord n).out (hn ⟨le_rfl, le_rfl⟩) (hτ n) ⟨hs.1, hs.2.trans hbτ⟩
      · refine Eventually.of_forall fun n s hs => ?_
        have hsτ : s = τ := le_antisymm ((mem_Icc.mp hs).2.trans hbτ)
          ((not_lt.mp ha).trans (mem_Icc.mp hs).1)
        rw [hsτ]
        exact hτ n
    exact hev.mono fun n hn => ⟨hn, fun s hs => absurd hs.1 (notMem_empty s)⟩
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hεt : ε = ⊤
    · refine Eventually.of_forall fun _ => ?_
      rw [hεt]
      exact le_top
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    set δ : ℝ := ε.toReal / 4 with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ2 : 0 < δ ^ 2 := by positivity
    have h2δ : ENNReal.ofReal (2 * δ) ≤ ε :=
      (ENNReal.ofReal_le_ofReal (by rw [hδ]; linarith)).trans (ENNReal.ofReal_toReal hεt).le
    obtain ⟨h1, -, hlim⟩ := hS _ (hcb (δ ^ 2)) (hcτ (δ ^ 2) hδ2)
    filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ0))] with n hn
    obtain ⟨r, ⟨D⟩, hr⟩ := fDistanceWithin_lt_iff.mp hn
    have hrδ : r < δ := (ENNReal.ofReal_lt_ofReal_iff hδ0).mp hr
    have hr0 : 0 < r := D.positive
    have hWU : parabolicTimes A 1 t₀ ∩ Icc a (min b (τ - δ ^ 2)) ⊆ parabolicTimes A 1 t₀ :=
      inter_subset_left
    let D1 := D.extendAmbientRestrict hAB hWU
    have hWW : parabolicTimes A 1 t₀ ∩ Icc a (min b (τ - δ ^ 2)) ⊆ B ∩ Icc a b := by
      intro s hs
      exact ⟨hAB hs.1, hs.2.1, hs.2.2.trans (hcb _)⟩
    have hnull : volume (((B ∩ Icc a b) \ (parabolicTimes A 1 t₀ ∩
        Icc a (min b (τ - δ ^ 2)))) ∩ Icc a (min b (τ - δ ^ 2))) = 0 :=
      measure_mono_null (by
        intro s hs
        exact ⟨hs.2, fun h => hs.1.2 ⟨h, hs.2⟩⟩) h1
    have hnew : NullMeasurableSet ((B ∩ Icc a b) \ (parabolicTimes A 1 t₀ ∩
        Icc a (min b (τ - δ ^ 2)))) volume := by
      have hset : (B ∩ Icc a b) \ (parabolicTimes A 1 t₀ ∩ Icc a (min b (τ - δ ^ 2))) =
          ((B ∩ Icc a b) \ Icc a (min b (τ - δ ^ 2))) ∪
            (((B ∩ Icc a b) \ (parabolicTimes A 1 t₀ ∩ Icc a (min b (τ - δ ^ 2)))) ∩
              Icc a (min b (τ - δ ^ 2))) := by
        ext s
        simp only [Set.mem_sdiff, mem_inter_iff, mem_union]
        tauto
      rw [hset]
      exact ((hBm.inter measurableSet_Icc).diff measurableSet_Icc).nullMeasurableSet.union
        (NullMeasurableSet.of_null hnull)
    have hvolnew : volume ((B ∩ Icc a b) \ (parabolicTimes A 1 t₀ ∩
        Icc a (min b (τ - δ ^ 2)))) ≤ ENNReal.ofReal (δ ^ 2) := by
      calc _ ≤ volume ((Icc a (min b (τ - δ ^ 2)) \ parabolicTimes A 1 t₀) ∪
            (Icc a b \ Icc a (min b (τ - δ ^ 2)))) := by
            refine measure_mono fun s hs => ?_
            by_cases hsc : s ∈ Icc a (min b (τ - δ ^ 2))
            · exact Or.inl ⟨hsc, fun h => hs.2 ⟨h, hsc⟩⟩
            · exact Or.inr ⟨hs.1.2, hsc⟩
        _ ≤ _ := measure_union_le _ _
        _ ≤ 0 + ENNReal.ofReal (δ ^ 2) := add_le_add h1.le (hgap _ hδ2)
        _ = _ := zero_add _
    have hvol : volume ((B ∩ Icc a b) \ (parabolicTimes A 1 t₀ ∩
        Icc a (min b (τ - δ ^ 2)))) + volume D1.exceptional ≤
          ENNReal.ofReal ((δ + r) ^ 2) := by
      calc _ ≤ ENNReal.ofReal (δ ^ 2) + ENNReal.ofReal (r ^ 2) :=
            add_le_add hvolnew D.volume_le
        _ = ENNReal.ofReal (δ ^ 2 + r ^ 2) :=
            (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
    let D2 := enlargeWindow (hWU.trans hAB) (inter_subset_left : B ∩ Icc a b ⊆ B) hWW
      (fun _ h => h.1 : (∅ : Set ℝ) ∩ Icc a b ⊆ ∅) D1 hnew (by linarith : r ≤ δ + r) hvol
    exact (fDistanceWithin_le_of_comparison D2).trans
      ((ENNReal.ofReal_le_ofReal (by linarith)).trans h2δ)

end RicciFlow.Bamler.Structure
