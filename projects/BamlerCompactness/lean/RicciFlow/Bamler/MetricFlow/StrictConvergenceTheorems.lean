/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TerminalStrictConvergence
import RicciFlow.Bamler.MetricFlow.ConjugateFlowConvergence
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindow
/-! # Strict convergence implies convergence within a correspondence
Journal Theorem 6.13. If metric flow pairs converge within a correspondence, uniformly over a
set containing a designated time `T` (on the whole domain or on compact time-intervals), then
probabilities at `T` converging strictly within the correspondence, the limit of finite first
moment, converge within the correspondence in the sense of Definition 6.10, and the conjugate
heat flows they generate on the closed pasts of `T` converge within the same correspondence in
the sense of Definition 6.7, uniformly over the part of the set not after `T`. The same holds
for points converging strictly, through their backward kernels.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal Topology
universe u v
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
  (C : Correspondence.{u, v} F A)

/-- Convergence of flows on the past restrictions within the past correspondence is
convergence of the same flows on the closed past truncations within the original
correspondence. -/
theorem ConjugateFlowConvergesWithin.of_past {T : ℝ}
    {ν : ∀ o, ((F o).restrict (inter_subset_left : I o ∩ Iic T ⊆ I o)).ConjugateHeatFlow}
    {J : Set ℝ}
    (h : ConjugateFlowConvergesWithin (C.past T) (fun o => I o ∩ Iic T) (fun _ => subset_rfl)
      (fullConjugate ν) J) :
    ConjugateFlowConvergesWithin C (fun o => I o ∩ Iic T) (fun _ => inter_subset_left) ν J := by
  obtain ⟨hJ0, hJn, E, hE, hgood, hvol, hW⟩ := h
  refine ⟨hJ0, hJn, E, fun n => ⟨(hE n).1, fun t ht => ((hE n).2 ht).1⟩,
    hgood.mono fun n hn => ⟨?_, ?_, ?_⟩, hvol, ?_⟩
  · intro t ht
    have h := hn.1 ht
    exact ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩
  · ext t
    constructor
    · rintro ⟨⟨hS, hA⟩, hEt⟩
      have h := (Set.ext_iff.mp hn.2.1 t).mp ⟨⟨hS, hA, hS.2⟩, hEt⟩
      exact ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩
    · rintro ⟨⟨hS, hA⟩, hEt⟩
      have h := (Set.ext_iff.mp hn.2.1 t).mpr ⟨⟨hS, hA, hS.2⟩, hEt⟩
      exact ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩
  · rintro t ⟨⟨hS, hA⟩, hEt⟩
    have h := hn.2.2 ⟨⟨hS, hA, hS.2⟩, hEt⟩
    exact ⟨h.1.1, h.2.1⟩
  · intro ε hε
    filter_upwards [hW ε hε] with n hn t htn ht0 hc htE
    exact hn t htn ht0 ⟨⟨hc.1, htn.2⟩, ⟨hc.2, ht0.2⟩⟩ htE

/-- Restrict convergence of conjugate heat flows from one ambient time window to a smaller
window cut out by a measurable set, changing the truncations and flows only outside it. -/
theorem ConjugateFlowConvergesWithin.restrictWindow {A' B W : Set ℝ} (hA' : A' ⊆ A)
    (hB : B ⊆ A) (hBA' : B ⊆ A') (hBW : B ⊆ W) (hA'W : A' ∩ W ⊆ B) (hW : MeasurableSet W)
    {S S' : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o} {hS' : ∀ o, S' o ⊆ I o}
    {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow}
    {μ' : ∀ o, ((F o).restrict (hS' o)).ConjugateHeatFlow} {J J' : Set ℝ}
    (h : ConjugateFlowConvergesWithin (C.restrictTime hA') S hS μ J)
    (hSB : ∀ o, S' o ∩ B = S o ∩ B)
    (hprob : ∀ o t (h' : t ∈ S' o) (h : t ∈ S o),
      (μ' o).probability ⟨t, h'⟩ = (μ o).probability ⟨t, h⟩)
    (hJJ : J' ⊆ J) (hJB : J' ⊆ B) (hJS : J' ⊆ S' none) :
    ConjugateFlowConvergesWithin (C.restrictTime hB) S' hS' μ' J' := by
  obtain ⟨-, hJn, E, hE, hgood, hvol, hWb⟩ := h
  have hS'S (o : Option ℕ) {t : ℝ} (ht : t ∈ S' o) (htB : t ∈ B) : t ∈ S o :=
    ((Set.ext_iff.mp (hSB o) t).mp ⟨ht, htB⟩).1
  have hSS' (o : Option ℕ) {t : ℝ} (ht : t ∈ S o) (htB : t ∈ B) : t ∈ S' o :=
    ((Set.ext_iff.mp (hSB o) t).mpr ⟨ht, htB⟩).1
  refine ⟨hJS, hJn.mono fun n hn t ht => hSS' _ (hn (hJJ ht)) (hJB ht), fun n => E n ∩ W,
    fun n => ⟨(hE n).1.inter hW.nullMeasurableSet, fun t ht => hA'W ⟨(hE n).2 ht.1, ht.2⟩⟩,
    hgood.mono fun n hn => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro t ⟨htJ, ht0⟩
    have h := hn.1 ⟨hJJ htJ, hS'S none ht0 (hJB htJ)⟩
    exact ⟨⟨hSS' _ h.1.1 (hJB htJ), hJB htJ⟩, fun he => h.2 he.1⟩
  · ext t
    constructor
    · rintro ⟨⟨hS1, htB⟩, hEt⟩
      have h := (Set.ext_iff.mp hn.2.1 t).mp
        ⟨⟨hS'S _ hS1 htB, hBA' htB⟩, fun he => hEt ⟨he, hBW htB⟩⟩
      exact ⟨⟨hSS' none h.1.1 htB, htB⟩, hEt⟩
    · rintro ⟨⟨hS1, htB⟩, hEt⟩
      have h := (Set.ext_iff.mp hn.2.1 t).mpr
        ⟨⟨hS'S none hS1 htB, hBA' htB⟩, fun he => hEt ⟨he, hBW htB⟩⟩
      exact ⟨⟨hSS' _ h.1.1 htB, htB⟩, hEt⟩
  · rintro t ⟨⟨hS1, htB⟩, hEt⟩
    have h := hn.2.2 ⟨⟨hS'S none hS1 htB, hBA' htB⟩, fun he => hEt ⟨he, hBW htB⟩⟩
    exact ⟨⟨h.1.1, htB⟩, ⟨h.2.1, htB⟩⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvol
      (fun _ => zero_le) (fun n => measure_mono inter_subset_left)
  · intro ε hε
    filter_upwards [hWb ε hε] with n hn t htn ht0 hc htE
    have htB : t ∈ B := hc.1.2
    have h := hn t (hS'S _ htn htB) (hS'S none ht0 htB) ⟨⟨hc.1.1, hBA' htB⟩, ⟨hc.2.1, hBA' htB⟩⟩
      fun he => htE ⟨he, hBW htB⟩
    rw [hprob (some n) t htn (hS'S _ htn htB), hprob none t ht0 (hS'S none ht0 htB)]
    exact h

variable {J : Set ℝ}

/-- Journal Theorem 6.13(a), the stronger form, for general flows: the flows generated on the
closed pasts of `T` converge within the same correspondence, uniformly over the part of the
retained set not after `T`. -/
theorem conjugateFlowConvergesWithin_terminalFlow (ν : ∀ o, (F o).ConjugateHeatFlow) {T : ℝ}
    (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (hfull : ((ν none).probability ⟨T, C.subset_domain none (hT none)⟩ :
      Measure ((F none).Slice ⟨T, C.subset_domain none (hT none)⟩)).support = univ)
    (hlim : Tendsto (fun n => C.fDistanceWithin (some n) none (ν (some n)) (ν none) J) atTop
      (𝓝 0))
    (μ : ∀ o, ProbabilityMeasure ((F o).Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    {x₀ : (F none).Slice ⟨T, C.subset_domain none (hT none)⟩}
    (hmom : wassersteinOnePrimal (μ none) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    ConjugateFlowConvergesWithin C (fun o => I o ∩ Iic T) (fun _ => inter_subset_left)
      (C.terminalFlow hT μ) (J ∩ Iic T) :=
  ConjugateFlowConvergesWithin.of_past C (conjugateFlowConvergesWithin_of_tendsto (C.past T)
    (C.terminalFlow hT μ) (C.tendsto_fDistanceWithin_terminalFlow ν hT hTJ hfull hlim μ hμ hmom))

/-- The window step of journal Theorem 6.13: convergence within a window `[a', T]` yields
convergence of the generated flows on any truncations agreeing with the closed pasts inside a
smaller window `[a, b]`, within the correspondence restricted to `[a, b]`. -/
theorem conjugateFlowConvergesWithin_window (ν : ∀ o, (F o).ConjugateHeatFlow) {T a' a b : ℝ}
    (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J) (ha'T : a' ≤ T)
    (hfull : ((ν none).probability ⟨T, C.subset_domain none (hT none)⟩ :
      Measure ((F none).Slice ⟨T, C.subset_domain none (hT none)⟩)).support = univ)
    (hlim : Tendsto (fun n =>
      (C.restrictTime (inter_subset_left : A ∩ Icc a' T ⊆ A)).fDistanceWithin
        (some n) none (ν (some n)) (ν none) (J ∩ Icc a' T)) atTop (𝓝 0))
    (μ : ∀ o, ProbabilityMeasure ((F o).Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    {x₀ : (F none).Slice ⟨T, C.subset_domain none (hT none)⟩}
    (hmom : wassersteinOnePrimal (μ none) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    {S' : Option ℕ → Set ℝ} (hS' : ∀ o, S' o ⊆ I o) (hS'T : ∀ o, S' o ⊆ Iic T)
    (hab : Icc a b ⊆ Icc a' T) (hS'ab : ∀ o, (I o ∩ Iic T) ∩ Icc a b ⊆ S' o) {J' : Set ℝ}
    (hJ' : J' ⊆ J ∩ Icc a b) (hJS : J' ⊆ S' none) :
    ConjugateFlowConvergesWithin (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)) S' hS'
      (fun o => conjugateFlowFrom (F o) ⟨T, C.subset_domain o (hT o)⟩ (μ o) (hS' o)
        fun _ hs => hS'T o hs) J' := by
  let CK := C.restrictTime (inter_subset_left : A ∩ Icc a' T ⊆ A)
  have hTK (o : Option ℕ) : T ∈ CK.times o :=
    ⟨hT o, C.subset_ambient o (hT o), ha'T, le_rfl⟩
  have hJK := (CK.volume_diff_times_none_eq_zero_of_tendsto ν hlim).2
  have h1 := CK.conjugateFlowConvergesWithin_terminalFlow (J := J ∩ Icc a' T) ν hTK
    ⟨hTJ, ha'T, le_rfl⟩ hfull hlim μ hμ hmom
  refine ConjugateFlowConvergesWithin.restrictWindow C (A' := A ∩ Icc a' T)
    (W := Icc a b) inter_subset_left inter_subset_left
    (fun t ht => ⟨ht.1, hab ht.2⟩) inter_subset_right
    (fun t ht => ⟨ht.1.1, ht.2⟩) measurableSet_Icc h1 (fun o => ?_)
    (fun o t _ _ => rfl) (fun t ht => ?_) (fun t ht => ?_) hJS
  · ext t
    constructor
    · rintro ⟨hS, hA, hab'⟩
      exact ⟨⟨hS' o hS, hS'T o hS⟩, hA, hab'⟩
    · rintro ⟨hS, hA, hab'⟩
      exact ⟨hS'ab o ⟨hS, hab'⟩, hA, hab'⟩
  · obtain ⟨htJ, htab⟩ := hJ' ht
    exact ⟨⟨htJ, hab htab⟩, (hab htab).2⟩
  · obtain ⟨htJ, htab⟩ := hJ' ht
    exact ⟨(hJK ⟨htJ, hab htab⟩).2.1, htab⟩

/-- A window `[a', T]` containing a compact interval of times before `T`. -/
theorem exists_window_of_subset {T a b : ℝ} {X Y : Set ℝ} (hX : X ⊆ Iic T)
    (hab : Icc a b ⊆ X) (hXY : X ⊆ Y) (hTY : T ∈ Y) :
    ∃ a', a' ≤ T ∧ a' ∈ Y ∧ Icc a b ⊆ Icc a' T := by
  by_cases h : a ≤ b
  · exact ⟨a, hX (hab ⟨le_rfl, h⟩), hXY (hab ⟨le_rfl, h⟩), fun t ht => ⟨ht.1, hX (hab ht)⟩⟩
  · exact ⟨T, le_rfl, hTY, fun t ht => absurd (ht.1.trans ht.2) h⟩

/-- Journal Theorem 6.13(a) for general flows: probabilities at `T` converging strictly
converge within the correspondence in the sense of Definition 6.10. -/
theorem measureConvergesWithin_of_strictlyConvergesWithin (ν : ∀ o, (F o).ConjugateHeatFlow)
    {T : ℝ} (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (hfull : ((ν none).probability ⟨T, C.subset_domain none (hT none)⟩ :
      Measure ((F none).Slice ⟨T, C.subset_domain none (hT none)⟩)).support = univ)
    (hlim : Tendsto (fun n => C.fDistanceWithin (some n) none (ν (some n)) (ν none) J) atTop
      (𝓝 0))
    (μ : ∀ o, ProbabilityMeasure ((F o).Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    {x₀ : (F none).Slice ⟨T, C.subset_domain none (hT none)⟩}
    (hmom : wassersteinOnePrimal (μ none) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    C.MeasureConvergesWithin (fun o => ⟨T, C.subset_domain o (hT o)⟩) μ J := by
  refine ⟨tendsto_const_nhds, fun a b hab => ?_⟩
  obtain ⟨a', ha'T, -, hab'⟩ := exists_window_of_subset (fun t ht => (show t < T from ht.2).le) hab
    (subset_univ _) (mem_univ T)
  have hlimK : Tendsto (fun n =>
      (C.restrictTime (inter_subset_left : A ∩ Icc a' T ⊆ A)).fDistanceWithin
        (some n) none (ν (some n)) (ν none) (J ∩ Icc a' T)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun _ => fDistanceWithin_restrictWindow_le measurableSet_Icc
  exact C.conjugateFlowConvergesWithin_window ν hT hTJ ha'T hfull hlimK μ hμ hmom
    (S' := fun o => I o ∩ Iio T) (fun _ => inter_subset_left)
    (fun _ t ht => mem_Iic.mpr (show t < T from ht.2).le)
    hab' (fun _ t ht => ⟨ht.1.1, (hab ht.2).2⟩) subset_rfl fun _ ht => hab ht.2
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Journal Theorem 6.13(a), stronger form: the flows generated on the closed pasts of `T`
converge within the same correspondence, uniformly over the retained times not after `T`. -/
theorem ConvergesWithin.conjugateFlowConvergesWithin_terminalFlow (h : ConvergesWithin P C J)
    {T : ℝ} (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (μ : ∀ o, ProbabilityMeasure ((P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    {x₀ : (P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩}
    (hmom : wassersteinOnePrimal (μ none) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    ConjugateFlowConvergesWithin C (fun o => (P o).times ∩ Iic T) (fun _ => inter_subset_left)
      (C.terminalFlow hT μ) (J ∩ Iic T) :=
  C.conjugateFlowConvergesWithin_terminalFlow (fun o => (P o).conjugate) hT hTJ
    ((P none).fullSupport _) h.2.2 μ hμ hmom

/-- Journal Theorem 6.13(a): probabilities at `T` converging strictly within the
correspondence, the limit of finite first moment, converge within it (Definition 6.10). -/
theorem ConvergesWithin.measureConvergesWithin (h : ConvergesWithin P C J) {T : ℝ}
    (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (μ : ∀ o, ProbabilityMeasure ((P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    {x₀ : (P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩}
    (hmom : wassersteinOnePrimal (μ none) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    C.MeasureConvergesWithin (fun o => ⟨T, C.subset_domain o (hT o)⟩) μ J :=
  C.measureConvergesWithin_of_strictlyConvergesWithin (fun o => (P o).conjugate) hT hTJ
    ((P none).fullSupport _) h.2.2 μ hμ hmom

private theorem window_tendsto (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected)
    {T a' : ℝ} (hT : T ∈ (P none).times) (ha' : a' ∈ (P none).times) :
    Tendsto (fun n => (C.restrictTime (inter_subset_left : A ∩ Icc a' T ⊆ A)).fDistanceWithin
      (some n) none (P (some n)).conjugate (P none).conjugate (J ∩ Icc a' T)) atTop (𝓝 0) :=
  (h a' T (hI.out ((P none).subset ha') ((P none).subset hT))).2.2

/-- Journal Theorem 6.13(a) on compact time-intervals: over an interval limit domain,
probabilities at `T` converging strictly converge within the correspondence. -/
theorem ConvergesWithinOnCompacts.measureConvergesWithin (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) {T : ℝ} (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (μ : ∀ o, ProbabilityMeasure ((P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    {x₀ : (P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩}
    (hmom : wassersteinOnePrimal (μ none) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    C.MeasureConvergesWithin (fun o => ⟨T, C.subset_domain o (hT o)⟩) μ J := by
  refine ⟨tendsto_const_nhds, fun a b hab => ?_⟩
  obtain ⟨a', ha'T, ha', hab'⟩ :=
    exists_window_of_subset (fun t ht => (show t < T from ht.2).le) hab
    inter_subset_left (C.subset_domain none (hT none))
  exact C.conjugateFlowConvergesWithin_window (fun o => (P o).conjugate) hT hTJ ha'T
    ((P none).fullSupport _) (window_tendsto h hI (C.subset_domain none (hT none)) ha') μ hμ
    hmom (S' := fun o => (P o).times ∩ Iio T) (fun _ => inter_subset_left)
    (fun _ t ht => mem_Iic.mpr (show t < T from ht.2).le) hab'
    (fun _ t ht => ⟨ht.1.1, (hab ht.2).2⟩) subset_rfl
    fun _ ht => hab ht.2

/-- Journal Theorem 6.13(a), stronger form on compact time-intervals: the flows generated on
the closed pasts of `T` converge within the correspondence on compact time-intervals. -/
theorem ConvergesWithinOnCompacts.conjugateFlowConvergesWithinOnCompacts_terminalFlow
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {T : ℝ}
    (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (μ : ∀ o, ProbabilityMeasure ((P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    {x₀ : (P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩}
    (hmom : wassersteinOnePrimal (μ none) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    ConjugateFlowConvergesWithinOnCompacts C (fun o => (P o).times ∩ Iic T)
      (fun _ => inter_subset_left) (C.terminalFlow hT μ) (J ∩ Iic T) := by
  intro a b hab
  obtain ⟨a', ha'T, ha', hab'⟩ := exists_window_of_subset (fun t ht => ht.2) hab
    inter_subset_left (C.subset_domain none (hT none))
  exact C.conjugateFlowConvergesWithin_window (fun o => (P o).conjugate) hT hTJ ha'T
    ((P none).fullSupport _) (window_tendsto h hI (C.subset_domain none (hT none)) ha') μ hμ
    hmom (S' := fun o => (P o).times ∩ Iic T) (fun _ => inter_subset_left) (fun _ _ ht => ht.2)
    hab' (fun _ _ ht => ht.1) (fun t ht => ⟨ht.1.1, ht.2⟩) fun _ ht => hab ht.2

private theorem dirac_moment {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] (x : X) :
    wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
      (Measure.dirac x).toProbabilityMeasure ≠ ∞ := by
  rw [wassersteinOnePrimal_self]
  exact ENNReal.zero_ne_top

private theorem terminalFlow_dirac {T : ℝ} (hT : ∀ o, T ∈ C.times o)
    (x : ∀ o, (P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩) :
    C.terminalFlow hT (fun o => (Measure.dirac (x o)).toProbabilityMeasure) =
      fun o => kernelFlowFrom (P o).flow ⟨T, C.subset_domain o (hT o)⟩ (x o)
        inter_subset_left fun _ hs => hs.2 :=
  funext fun _ => conjugateFlowFrom_dirac _ _ _ _ _

/-- Journal Theorem 6.13(b): points at `T` converging strictly within the correspondence
converge within it, and their backward kernels on the closed pasts of `T` converge within the
same correspondence, uniformly over the retained times not after `T`. -/
theorem ConvergesWithin.pointConvergesWithin (h : ConvergesWithin P C J) {T : ℝ}
    (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (x : ∀ o, (P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩)
    (hx : Tendsto (fun n => C.embedding (some n) ⟨T, hT (some n)⟩ (x (some n))) atTop
      (𝓝 (C.embedding none ⟨T, hT none⟩ (x none)))) :
    C.PointConvergesWithin (fun o => ⟨T, C.subset_domain o (hT o)⟩) x J ∧
      ConjugateFlowConvergesWithin C (fun o => (P o).times ∩ Iic T) (fun _ => inter_subset_left)
        (fun o => kernelFlowFrom (P o).flow ⟨T, C.subset_domain o (hT o)⟩ (x o)
          inter_subset_left fun _ hs => hs.2) (J ∩ Iic T) := by
  have hμ := (C.strictlyConvergesWithin_dirac_iff hT x).mpr hx
  refine ⟨h.measureConvergesWithin hT hTJ _ hμ (dirac_moment (x none)), ?_⟩
  have h2 := h.conjugateFlowConvergesWithin_terminalFlow hT hTJ _ hμ (dirac_moment (x none))
  rwa [terminalFlow_dirac hT x] at h2

/-- Journal Theorem 6.13(b) on compact time-intervals. -/
theorem ConvergesWithinOnCompacts.pointConvergesWithin (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) {T : ℝ} (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (x : ∀ o, (P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩)
    (hx : Tendsto (fun n => C.embedding (some n) ⟨T, hT (some n)⟩ (x (some n))) atTop
      (𝓝 (C.embedding none ⟨T, hT none⟩ (x none)))) :
    C.PointConvergesWithin (fun o => ⟨T, C.subset_domain o (hT o)⟩) x J ∧
      ConjugateFlowConvergesWithinOnCompacts C (fun o => (P o).times ∩ Iic T)
        (fun _ => inter_subset_left)
        (fun o => kernelFlowFrom (P o).flow ⟨T, C.subset_domain o (hT o)⟩ (x o)
          inter_subset_left fun _ hs => hs.2) (J ∩ Iic T) := by
  have hμ := (C.strictlyConvergesWithin_dirac_iff hT x).mpr hx
  refine ⟨h.measureConvergesWithin hI hT hTJ _ hμ (dirac_moment (x none)), ?_⟩
  have h2 := h.conjugateFlowConvergesWithinOnCompacts_terminalFlow hI hT hTJ _ hμ
    (dirac_moment (x none))
  rwa [terminalFlow_dirac hT x] at h2
end Bamler.MetricFlowPair
