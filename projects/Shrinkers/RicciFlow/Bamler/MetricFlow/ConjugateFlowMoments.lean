/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowDefect
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepoint
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems
/-! # Uniform convergence of conjugate heat flows under finite first moments
Journal Theorem 6.15(b), the finite-first-moment assertion. If metric flow pairs converge within
a correspondence, uniformly over `J`, then conjugate heat flows converging within the same
correspondence, whose limit has finite first moment near its terminal time, converge uniformly
over the part of `J` before any time below the terminal time, and time-wise at every earlier
time at which the pairs converge time-wise.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal Topology
universe u v
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A} {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
  {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow}

/-- Splice convergence of flows on the closed pasts of `T` with convergence of given flows on
truncations agreeing with them up to `T`: the given flows converge uniformly over any retained
set of the past part. -/
theorem ConjugateFlowConvergesWithin.combine_past {T : ℝ}
    {ν : ∀ o, ((F o).restrict (inter_subset_left : I o ∩ Iic T ⊆ I o)).ConjugateHeatFlow}
    {J₁ J₂ : Set ℝ}
    (h₁ : ConjugateFlowConvergesWithin C (fun o => I o ∩ Iic T) (fun _ => inter_subset_left) ν J₁)
    (h₂ : ConjugateFlowConvergesWithin C S hS μ J₂)
    (hagree : ∀ o s (hs : s ∈ S o) (hs' : s ∈ I o ∩ Iic T),
      (ν o).probability ⟨s, hs'⟩ = (μ o).probability ⟨s, hs⟩)
    (hST : ∀ o, S o ∩ Iic T = I o ∩ Iic T) {J : Set ℝ} (hJ : J ⊆ J₁) (hJS : J ⊆ S none) :
    ConjugateFlowConvergesWithin C S hS μ J := by
  obtain ⟨hJ1, hJn1, E₁, hE₁, hg₁, hv₁, hW₁⟩ := h₁
  obtain ⟨-, -, E₂, hE₂, hg₂, hv₂, hW₂⟩ := h₂
  have hmemS (o : Option ℕ) {t : ℝ} (ht : t ∈ I o ∩ Iic T) : t ∈ S o :=
    ((Set.ext_iff.mp (hST o) t).mpr ht).1
  have hmemI (o : Option ℕ) {t : ℝ} (ht : t ∈ S o) (hT : t ≤ T) : t ∈ I o ∩ Iic T :=
    (Set.ext_iff.mp (hST o) t).mp ⟨ht, hT⟩
  let E : ℕ → Set ℝ := fun n => (E₁ n ∩ Iic T) ∪ (E₂ n ∩ Ioi T)
  have hlo (o : Option ℕ) (n : ℕ) {t : ℝ} (hT : t ≤ T) :
      t ∈ (S o ∩ A) \ E n ↔ t ∈ ((I o ∩ Iic T) ∩ A) \ E₁ n := by
    constructor
    · rintro ⟨⟨hs, ha⟩, he⟩
      exact ⟨⟨hmemI o hs hT, ha⟩, fun h => he (Or.inl ⟨h, hT⟩)⟩
    · rintro ⟨⟨hs, ha⟩, he⟩
      refine ⟨⟨hmemS o hs, ha⟩, ?_⟩
      rintro (h | h)
      · exact he h.1
      · exact not_lt.mpr hT (mem_Ioi.mp h.2)
  have hhi (o : Option ℕ) (n : ℕ) {t : ℝ} (hT : T < t) :
      t ∈ (S o ∩ A) \ E n ↔ t ∈ (S o ∩ A) \ E₂ n := by
    constructor
    · rintro ⟨hs, he⟩
      exact ⟨hs, fun h => he (Or.inr ⟨h, hT⟩)⟩
    · rintro ⟨hs, he⟩
      refine ⟨hs, ?_⟩
      rintro (h | h)
      · exact not_lt.mpr (mem_Iic.mp h.2) hT
      · exact he h.1
  refine ⟨hJS, hJn1.mono fun n hn t ht => hmemS _ (hn (hJ ht)), E, fun n =>
    ⟨((hE₁ n).1.inter measurableSet_Iic.nullMeasurableSet).union
      ((hE₂ n).1.inter measurableSet_Ioi.nullMeasurableSet),
      union_subset (inter_subset_left.trans (hE₁ n).2) (inter_subset_left.trans (hE₂ n).2)⟩,
    (hg₁.and hg₂).mono fun n hn => ⟨?_, ?_, ?_⟩, ?_, fun ε hε => ?_⟩
  · rintro t ⟨htJ, -⟩
    have h := hn.1.1 ⟨hJ htJ, hJ1 (hJ htJ)⟩
    exact (hlo _ n h.1.1.2).mpr h
  · ext t
    rcases le_or_gt t T with hT | hT
    · rw [hlo _ n hT, hlo _ n hT, hn.1.2.1]
    · rw [hhi _ n hT, hhi _ n hT, hn.2.2.1]
  · intro t ht
    rcases le_or_gt t T with hT | hT
    · exact hn.1.2.2 ((hlo _ n hT).mp ht)
    · exact hn.2.2.2 ((hhi _ n hT).mp ht)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hv₁.add hv₂) (fun _ => zero_le) fun n => ?_
    exact (measure_union_le _ _).trans
      (add_le_add (measure_mono inter_subset_left) (measure_mono inter_subset_left))
  · filter_upwards [hW₁ ε hε, hW₂ ε hε] with n hn₁ hn₂ t htn ht₀ hc htE
    rcases le_or_gt t T with hT | hT
    · have h := hn₁ t (hmemI _ htn hT) (hmemI none ht₀ hT) hc fun he => htE (Or.inl ⟨he, hT⟩)
      rwa [hagree _ t htn, hagree none t ht₀] at h
    · exact hn₂ t htn ht₀ hc fun he => htE (Or.inr ⟨he, hT⟩)
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Journal Theorem 6.15(b), finite first moments: let the pairs converge within the
correspondence uniformly over `J`, and conjugate heat flows on past truncations converge within
the same correspondence, the limit truncation lying before `Tf` and containing the actual times
before it. If the limit interval contains `(T', Tf)` and the limit conjugate heat flow has finite
first moment after `T' < Tf`, the convergence is uniform over the times of `J` not after `T'`. -/
theorem ConvergesWithin.conjugateFlowConvergesWithin_of_moments (h : ConvergesWithin P C J)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithin C S hS μ J₀)
    {T' Tf : ℝ} (hT' : T' < Tf) (hIoo : Ioo T' Tf ⊆ I none)
    (hSpast : (P none).times ∩ Iio Tf ⊆ S none)
    (hmom : ∀ t (ht : t ∈ S none), T' < t →
      ∃ x₀ : ((P none).flow.restrict (hS none)).Slice ⟨t, ht⟩,
        wassersteinOnePrimal ((μ none).probability ⟨t, ht⟩)
          (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    ConjugateFlowConvergesWithin C S hS μ (J ∩ Iic T') := by
  classical
  have hJA : J ⊆ C.times none := by
    obtain ⟨n, hn⟩ := h.2.1.exists
    exact fun t ht => (hn ht).2
  have hJS : J ∩ Iic T' ⊆ S none := fun t ht =>
    hSpast ⟨C.subset_domain none (hJA ht.1), (mem_Iic.mp ht.2).trans_lt hT'⟩
  -- the limit truncation keeps positive volume after `T'`
  have hpos : volume ((S none ∩ A) ∩ Ioo T' Tf) ≠ 0 := by
    have hsub : Ioo T' Tf \ ((I none \ (P none).times) ∪ (I none \ A)) ⊆
        (S none ∩ A) ∩ Ioo T' Tf := by
      intro t ⟨ht, hn⟩
      have hI := hIoo ht
      have hP : t ∈ (P none).times := by by_contra hc; exact hn (Or.inl ⟨hI, hc⟩)
      have hA : t ∈ A := by by_contra hc; exact hn (Or.inr ⟨hI, hc⟩)
      exact ⟨⟨hSpast ⟨hP, ht.2⟩, hA⟩, ht⟩
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub))
    rw [measure_sdiff_null (measure_union_null (P none).null_compl h.1), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hT')
  rw [conjugateFlowConvergesWithin_iff_defect]
  refine ⟨hJS, ?_, ?_⟩
  · obtain ⟨-, -, E, -, hgood, hvol, -⟩ := hμ
    filter_upwards [hgood, hvol.eventually_lt_const (pos_iff_ne_zero.mpr hpos), h.2.1]
      with n hn hvn hJn t ht
    obtain ⟨s, hsG, hsE⟩ := not_subset.mp fun hsub => (measure_mono hsub).not_gt hvn
    have hs' : s ∈ (S (some n) ∩ A) \ E n := by
      rw [hn.2.1]
      exact ⟨hsG.1, hsE⟩
    exact hdown _ t (C.subset_domain _ (hJn ht.1).1) s hs'.1.1
      ((mem_Iic.mp ht.2).trans hsG.2.1.le)
  -- the defect tends to zero, by contradiction along a bad subsequence
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ns, hns, hbad⟩ :=
    extraction_of_frequently_atTop (hcon.mono fun _ hn => lt_of_not_ge hn)
  obtain ⟨κ₁, hκ₁, N₁, hN₁, htw₁⟩ := hμ.exists_subsequence_ae_strict hns
  obtain ⟨κ₂, hκ₂, E, -, -, -, hEnull, -, -, htw₂⟩ :=
    (h.comp_strictMono (hns.comp hκ₁)).exists_subsequence_timewise
  have hZ : volume ((I none \ (P none).times) ∪ (I none \ A) ∪ N₁ ∪ ⋂ N, E N) = 0 :=
    measure_union_null (measure_union_null (measure_union_null (P none).null_compl h.1) hN₁)
      hEnull
  obtain ⟨T, hTab, hTZ⟩ := exists_mem_Ioo_notMem_of_null hT' hZ
  have hTI : T ∈ I none := hIoo hTab
  have hTP : T ∈ (P none).times := by
    by_contra hn
    exact hTZ (Or.inl (Or.inl (Or.inl ⟨hTI, hn⟩)))
  have hTA : T ∈ A := by
    by_contra hn
    exact hTZ (Or.inl (Or.inl (Or.inr ⟨hTI, hn⟩)))
  have hTS : T ∈ S none := hSpast ⟨hTP, hTab.2⟩
  obtain ⟨hev₁, hW₁⟩ := htw₁ T ⟨⟨hTS, hTA⟩, fun hn => hTZ (Or.inl (Or.inr hn))⟩
  have hconvT := htw₂ T ⟨hTI, fun hn => hTZ (Or.inr hn)⟩
  have hκ₂t := hκ₂.tendsto_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hκ₂t.eventually hev₁).and hconvT.2.1)
  let g' : ℕ → ℕ := fun k => ns (κ₁ (κ₂ (k + N₀)))
  have hg' : StrictMono g' := fun a b hab =>
    hns (hκ₁ (hκ₂ (Nat.add_lt_add_right hab N₀)))
  have hshift : Tendsto (fun k => κ₂ (k + N₀)) atTop atTop :=
    hκ₂t.comp (tendsto_add_atTop_nat N₀)
  let C' := C.reindex (Option.map g')
  have hT'' : ∀ o : Option ℕ, T ∈ C'.times o := by
    rintro (_ | k)
    · exact ((hN₀ N₀ le_rfl).2 (Or.inr rfl)).2
    · exact (hN₀ (k + N₀) le_add_self).1.2.1
  have hTS' : ∀ o : Option ℕ, T ∈ S (o.map g') := by
    rintro (_ | k)
    · exact hTS
    · exact (hN₀ (k + N₀) le_add_self).1.1
  let μ' : ∀ o : Option ℕ,
      ProbabilityMeasure ((P (o.map g')).flow.Slice ⟨T, C'.subset_domain o (hT'' o)⟩) :=
    fun o => (μ (o.map g')).probability ⟨T, hTS' o⟩
  have hμ' : C'.StrictlyConvergesWithin hT'' μ' := by
    rw [StrictlyConvergesWithin, ENNReal.tendsto_nhds_zero]
    intro δ hδ
    filter_upwards [hshift.eventually (hW₁ δ hδ)] with k hk
    exact hk (hTS' (some k)) hTS ⟨hT'' (some k), hT'' none⟩
  have hlim' : Tendsto (fun k => C'.fDistanceWithin (some k) none (P ((some k).map g')).conjugate
      (P none).conjugate (J ∪ {T})) atTop (𝓝 0) := by
    have := hconvT.2.2.comp (tendsto_add_atTop_nat N₀)
    simp only [MetricFlow.Correspondence.fDistanceWithin_reindex, Option.map_some,
      Option.map_none, Function.comp_def] at this
    exact this.congr fun k =>
      (MetricFlow.Correspondence.fDistanceWithin_reindex (Option.map g')).symm
  obtain ⟨x₀, hx₀⟩ := hmom T hTS hTab.1
  have h613 := C'.conjugateFlowConvergesWithin_terminalFlow
    (fun o : Option ℕ => (P (o.map g')).conjugate) hT'' (J := J ∪ {T}) (Or.inr rfl)
    ((P none).fullSupport _) hlim' μ' hμ' (x₀ := x₀) hx₀
  have hST : ∀ o : Option ℕ, S (o.map g') ∩ Iic T = (P (o.map g')).times ∩ Iic T := by
    intro o
    ext t
    exact ⟨fun ht => ⟨hS _ ht.1, ht.2⟩,
      fun ht => ⟨hdown _ t ht.1 T (hTS' o) ht.2, ht.2⟩⟩
  have hcomb := ConjugateFlowConvergesWithin.combine_past h613 (hμ.comp_strictMono hg')
    (fun o s hs hs' => conjugateFlowFrom_probability_eq _ _ _ (hTS' o) _ _ hs hs') hST
    (J := J ∩ Iic T') (fun t ht => ⟨Or.inl ht.1, (mem_Iic.mp ht.2).trans hTab.1.le⟩) hJS
  obtain ⟨-, -, hD⟩ := conjugateFlowConvergesWithin_iff_defect.mp hcomb
  obtain ⟨k, hk⟩ := (hD.eventually (ge_mem_nhds hε)).exists
  exact (hbad (κ₁ (κ₂ (k + N₀)))).not_ge hk

/-- Journal Theorem 6.15(b), the time-wise clause: under finite first moments near the terminal
time, the convergence of the conjugate heat flows is time-wise at every time before the terminal
time at which the pairs converge time-wise; in particular their embedded probabilities converge
strictly there. -/
theorem ConvergesWithin.conjugateFlowConvergesWithin_timewise_of_moments {t : ℝ}
    (h : ConvergesWithin P C (J ∪ {t}))
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithin C S hS μ J₀)
    {T' Tf : ℝ} (hT' : T' < Tf) (htf : t < Tf) (hIoo : Ioo T' Tf ⊆ I none)
    (hSpast : (P none).times ∩ Iio Tf ⊆ S none)
    (hmom : ∀ s (hs : s ∈ S none), T' < s →
      ∃ x₀ : ((P none).flow.restrict (hS none)).Slice ⟨s, hs⟩,
        wassersteinOnePrimal ((μ none).probability ⟨s, hs⟩)
          (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    ConjugateFlowConvergesWithin C S hS μ ((J ∪ {t}) ∩ Iic (max T' t)) :=
  h.conjugateFlowConvergesWithin_of_moments hS hdown hμ (max_lt hT' htf)
    (fun _ hs => hIoo ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩) hSpast
    fun s hs hs' => hmom s hs ((le_max_left _ _).trans_lt hs')
end Bamler.MetricFlowPair
