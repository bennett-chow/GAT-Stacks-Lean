/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceTerminalDomination
import RicciFlow.Bamler.MetricFlow.CorrespondenceTriangle
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.MeasureTheory.WassersteinOne.BoundedDensityApproximation
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric
/-! # Strict convergence of terminal probabilities and convergence of their flows
Journal Lemma 6.17 with Claim 6.17.1. Let conjugate heat flows converge within a correspondence,
uniformly over a set containing a designated time `T`, with full support of the limit at `T`.
Probabilities at `T` converging strictly within the correspondence, the limit having finite
first moment, generate conjugate heat flows on the pasts of `T` whose within-distance in the
past correspondence, retaining the past part of the designated times, tends to zero.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal Topology
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence

section SameIndex
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  (C : Correspondence.{u, v} F A) (k : ι)

/-- For one indexed flow, the ambient backward-kernel cost of two terminal points is at most
their distance. -/
theorem kernelTransportCost_self_le (s t : C.commonTimes k k) (hst : s ≤ t)
    (p : (F k).Slice (C.leftTime k k t) × (F k).Slice (C.rightTime k k t)) :
    C.kernelTransportCost k k s t hst p ≤ edist p.1 p.2 :=
  (wassersteinOnePrimal_map_eq_of_complete_source
    ((F k).kernelProbability (C.leftTime k k s) (C.leftTime k k t) hst p.1)
    ((F k).kernelProbability (C.leftTime k k s) (C.leftTime k k t) hst p.2)
    (C.isometry_embedding k ⟨s, s.2.1⟩)).trans_le
    ((F k).wassersteinOnePrimal_kernel_le_edist _ _ hst _ _)

/-- Two conjugate heat flows on one indexed flow, with every comparison time at or before a
designated embedded time `T`, are within the terminal transport distance at `T`, once the
ambient times missed by the flow are null. -/
theorem fDistanceWithin_self_le_of_terminal (μ ν : (F k).ConjugateHeatFlow) {J : Set ℝ}
    {T : ℝ} (hT : T ∈ C.times k) (hA : A ⊆ Iic T) (hJ : J ⊆ C.times k)
    (hnull : volume (A \ C.times k) = 0) {r : ℝ} (hr : 0 < r)
    (hb : wassersteinOnePrimal (μ.probability ⟨T, C.subset_domain k hT⟩)
      (ν.probability ⟨T, C.subset_domain k hT⟩) ≤ ENNReal.ofReal r) :
    C.fDistanceWithin k k μ ν J ≤ ENNReal.ofReal r := by
  classical
  have hE : A \ (A \ C.times k) ⊆ C.commonTimes k k := fun t ht => by
    have h : t ∈ C.times k := by by_contra h; exact ht.2 ⟨ht.1, h⟩
    exact ⟨h, h⟩
  choose q hq hcost using fun t : (A \ (A \ C.times k) : Set ℝ) =>
    exists_isCoupling_lintegral_edist_eq
      (μ.probability (C.leftTime k k ⟨t, hE t.2⟩))
      (ν.probability (C.rightTime k k ⟨t, hE t.2⟩))
  have hslice (t : (A \ (A \ C.times k) : Set ℝ)) :
      wassersteinOnePrimal (μ.probability (C.leftTime k k ⟨t, hE t.2⟩))
        (ν.probability (C.rightTime k k ⟨t, hE t.2⟩)) ≤ ENNReal.ofReal r :=
    (ConjugateHeatFlow.wassersteinOnePrimal_le (F k) μ ν _ ⟨T, C.subset_domain k hT⟩
      (hA t.2.1)).trans hb
  exact fDistanceWithin_le_of_comparison {
    positive := hr
    exceptional := A \ C.times k
    measurable_exceptional := NullMeasurableSet.of_null hnull
    exceptional_subset := sdiff_subset
    retained := fun t ht => ⟨C.subset_ambient k (hJ ht), fun h => h.2 (hJ ht)⟩
    defined := hE
    coupling := q
    isCoupling := hq
    volume_le := by rw [hnull]; exact zero_le
    kernel_cost_le := fun s t hst =>
      (lintegral_mono fun p => C.kernelTransportCost_self_le k ⟨s, hE s.2⟩ ⟨t, hE t.2⟩ hst p).trans
        ((hcost t).trans_le (hslice t)) }
end SameIndex

section Sequence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
  (C : Correspondence.{u, v} F A)

/-- Within-distances tending to zero force the ambient times missed by the limit flow, and
by the source flows, to be null, and the retained times to be embedded for the limit. -/
theorem volume_diff_times_none_eq_zero_of_tendsto (ν : ∀ o, (F o).ConjugateHeatFlow)
    (hlim : Tendsto (fun n => C.fDistanceWithin (some n) none (ν (some n)) (ν none) J) atTop
      (𝓝 0)) :
    volume (A \ C.times none) = 0 ∧ J ⊆ C.times none := by
  have hcomp (δ : ℝ) (hδ : 0 < δ) : ∃ n r, ∃ B : C.AdmissibleComparison (some n) none
      (ν (some n)) (ν none) J r, r < δ := by
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)).exists
    obtain ⟨r, ⟨B⟩, hr⟩ := fDistanceWithin_lt_iff.mp hn
    exact ⟨n, r, B, (ENNReal.ofReal_lt_ofReal_iff hδ).mp hr⟩
  refine ⟨le_antisymm ?_ zero_le, ?_⟩
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨n, r, B, hr⟩ := hcomp (Real.sqrt ε) (Real.sqrt_pos.mpr (by exact_mod_cast hε))
    have hsub : A \ C.times none ⊆ B.exceptional := fun t ht => by
      by_contra h
      exact ht.2 (B.defined ⟨ht.1, h⟩).2
    calc volume (A \ C.times none) ≤ volume B.exceptional := measure_mono hsub
      _ ≤ ENNReal.ofReal (r ^ 2) := B.volume_le
      _ ≤ ENNReal.ofReal (ε : ℝ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc r ^ 2 ≤ Real.sqrt (ε : ℝ) ^ 2 := pow_le_pow_left₀ B.positive.le hr.le 2
          _ = ε := Real.sq_sqrt ε.2
      _ = 0 + ε := by simp
  · obtain ⟨n, r, B, -⟩ := hcomp 1 one_pos
    exact fun t ht => (B.subset_commonTimes ht).2

/-- The conjugate heat flows on the past restrictions of the flows generated by probabilities
at a time `T` embedded for every flow. -/
def terminalFlow {T : ℝ} (hT : ∀ o, T ∈ C.times o)
    (μ : ∀ o, ProbabilityMeasure ((F o).Slice ⟨T, C.subset_domain o (hT o)⟩)) (o : Option ℕ) :
    ((F o).restrict (inter_subset_left : I o ∩ Iic T ⊆ I o)).ConjugateHeatFlow :=
  conjugateFlowFrom (F o) ⟨T, C.subset_domain o (hT o)⟩ (μ o) inter_subset_left
    fun _ hs => hs.2

/-- Journal Lemma 6.17: let the flows converge within the correspondence uniformly over a set
containing `T`, with limit of full support at `T`. Probabilities at `T` converging strictly
within the correspondence, with limit of finite first moment, generate flows on the pasts of
`T` converging within the past correspondence, uniformly over the past part of the set. -/
theorem tendsto_fDistanceWithin_terminalFlow (ν : ∀ o, (F o).ConjugateHeatFlow) {T : ℝ}
    (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (hfull : ((ν none).probability ⟨T, C.subset_domain none (hT none)⟩ :
      Measure ((F none).Slice ⟨T, C.subset_domain none (hT none)⟩)).support = univ)
    (hlim : Tendsto (fun n => C.fDistanceWithin (some n) none (ν (some n)) (ν none) J) atTop
      (𝓝 0))
    (μ : ∀ o, ProbabilityMeasure ((F o).Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    {x₀ : (F none).Slice ⟨T, C.subset_domain none (hT none)⟩}
    (hmom : wassersteinOnePrimal (μ none) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    Tendsto (fun n => (C.past T).fDistanceWithin (some n) none (C.terminalFlow hT μ (some n))
      (C.terminalFlow hT μ none) (J ∩ Iic T)) atTop (𝓝 0) := by
  classical
  obtain ⟨hnull, hJnone⟩ := C.volume_diff_times_none_eq_zero_of_tendsto ν hlim
  have hTmem (o : Option ℕ) : T ∈ I o ∩ Iic T :=
    ⟨C.subset_domain o (hT o), mem_Iic.mpr le_rfl⟩
  have hterm (o : Option ℕ) : (C.terminalFlow hT μ o).probability ⟨T, hTmem o⟩ = μ o :=
    conjugateFlowFrom_probability_terminal _ _ _ _ _ (hTmem o)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, -, he0, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have he : 0 < e := ENNReal.ofReal_pos.mp he0
  set e' : ℝ := e / 4
  have he' : 0 < e' := by positivity
  -- Claim 6.17.1: a dominated approximation of the limit terminal probability
  obtain ⟨μe, a, ha, hdom, happrox⟩ := exists_le_smul_wassersteinOnePrimal_lt (μ none)
    ((ν none).probability ⟨T, C.subset_domain none (hT none)⟩) hfull hmom
    (ENNReal.ofReal_pos.mpr he')
  let ρ : ((F none).restrict (inter_subset_left : I none ∩ Iic T ⊆ I none)).ConjugateHeatFlow :=
    conjugateFlowFrom (F none) ⟨T, C.subset_domain none (hT none)⟩ μe inter_subset_left
      fun _ hs => hs.2
  have hρT : ρ.probability ⟨T, hTmem none⟩ = μe :=
    conjugateFlowFrom_probability_terminal _ _ _ _ _ (hTmem none)
  -- (6.18): the dominated approximation is close to the limit flow on the same index
  have h618 : (C.past T).fDistanceWithin none none ρ (C.terminalFlow hT μ none) (J ∩ Iic T) ≤
      ENNReal.ofReal e' := by
    refine (C.past T).fDistanceWithin_self_le_of_terminal none ρ _ (T := T)
      (⟨hT none, mem_Iic.mpr le_rfl⟩ : T ∈ C.times none ∩ Iic T) inter_subset_right
      (fun t ht => (⟨hJnone ht.1, ht.2⟩ : t ∈ C.times none ∩ Iic T))
      (measure_mono_null (fun t ht => (⟨ht.1.1, fun h => ht.2 ⟨h, ht.1.2⟩⟩ :
        t ∈ A \ C.times none)) hnull) he' ?_
    change wassersteinOnePrimal (ρ.probability ⟨T, hTmem none⟩)
      ((C.terminalFlow hT μ none).probability ⟨T, hTmem none⟩) ≤ _
    rw [hρT, hterm]
    change wassersteinOnePrimal μe (μ none) ≤ _
    rw [wassersteinOnePrimal_comm]
    exact happrox.le
  -- the two eventual smallness conditions
  have hd : ∀ᶠ n in atTop, 4 * a * C.fDistanceWithin none (some n) (ν none) (ν (some n)) J ≤
      ENNReal.ofReal e' := by
    have hlim' : Tendsto (fun n => 4 * a * C.fDistanceWithin none (some n) (ν none)
        (ν (some n)) J) atTop (𝓝 0) := by
      have h4 : (4 : ℝ≥0∞) ≠ ∞ := by norm_num
      have := ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.mul_ne_top h4 ha))
      simpa only [mul_zero, fDistanceWithin_comm (i := none)] using this
    exact (hlim'.eventually_lt_const (ENNReal.ofReal_pos.mpr he')).mono fun _ h => h.le
  have hs : ∀ᶠ n in atTop, wassersteinOnePrimal
      ((μ (some n)).map (C.embedding (some n) ⟨T, hT (some n)⟩))
      ((μ none).map (C.embedding none ⟨T, hT none⟩)) ≤ ENNReal.ofReal e' :=
    (hμ.eventually_lt_const (ENNReal.ofReal_pos.mpr he')).mono fun _ h => h.le
  filter_upwards [hd, hs] with n hdn hsn
  -- (6.19): Lemma 6.16 for the dominated approximation against the source flow
  have h619 := fDistanceWithin_past_le_of_terminal_le_smul C none (some n) (ν none)
    (ν (some n)) (J := J) ⟨hT none, hT (some n)⟩ hTJ ρ (C.terminalFlow hT μ (some n)) ha
    (by rw [hρT]; exact hdom)
  have hW : wassersteinOnePrimal ((ρ.probability ⟨T, hTmem none⟩).map
        (C.embedding none ⟨T, hT none⟩))
      (((C.terminalFlow hT μ (some n)).probability ⟨T, hTmem (some n)⟩).map
        (C.embedding (some n) ⟨T, hT (some n)⟩)) ≤ ENNReal.ofReal e' + ENNReal.ofReal e' := by
    rw [hρT, hterm]
    refine (wassersteinOnePrimal_map_triangle μe (μ none) (μ (some n))
      (C.isometry_embedding none ⟨T, hT none⟩) (C.isometry_embedding none ⟨T, hT none⟩)
      (C.isometry_embedding (some n) ⟨T, hT (some n)⟩)).trans (add_le_add ?_ ?_)
    · rw [wassersteinOnePrimal_map_eq_of_complete_source _ _
        (C.isometry_embedding none ⟨T, hT none⟩), wassersteinOnePrimal_comm]
      exact happrox.le
    · rw [wassersteinOnePrimal_map_comm _ _ (C.isometry_embedding none ⟨T, hT none⟩)
        (C.isometry_embedding (some n) ⟨T, hT (some n)⟩)]
      exact hsn
  calc (C.past T).fDistanceWithin (some n) none (C.terminalFlow hT μ (some n))
        (C.terminalFlow hT μ none) (J ∩ Iic T)
      ≤ (C.past T).fDistanceWithin (some n) none (C.terminalFlow hT μ (some n)) ρ (J ∩ Iic T) +
          (C.past T).fDistanceWithin none none ρ (C.terminalFlow hT μ none) (J ∩ Iic T) :=
        fDistanceWithin_triangle
    _ ≤ (ENNReal.ofReal e' + (ENNReal.ofReal e' + ENNReal.ofReal e')) + ENNReal.ofReal e' := by
        refine add_le_add ?_ h618
        rw [fDistanceWithin_comm]
        exact h619.trans (add_le_add hdn hW)
    _ = ENNReal.ofReal (4 * e') := by
        rw [show 4 * e' = e' + (e' + e') + e' by ring, ENNReal.ofReal_add (by positivity)
          he'.le, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add he'.le he'.le]
    _ ≤ ε := by
        rw [show 4 * e' = e by ring]
        exact heε.le
end Sequence
end Bamler.MetricFlow.Correspondence
