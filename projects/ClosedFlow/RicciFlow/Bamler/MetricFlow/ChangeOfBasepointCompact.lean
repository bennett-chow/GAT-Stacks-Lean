/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepoint
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact
/-! # The change of basepoint theorem on compact time-intervals
Journal Theorem 6.18, compact-interval form. Let metric flow pairs converge within a
correspondence on compact time-intervals, uniformly over a set `J`, and let conjugate heat flows
on past truncations of the actual flows converge within the same correspondence. Under either
terminal condition of the source, for every compact interval of the limit domain, the actual
flows restricted to the truncations, paired with the new conjugate heat flows, converge within
the correspondence restricted to the limit truncation and then to that interval, uniformly over
the part of `J` in it.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal Topology
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}

/-- Within-distances in a time restriction of a reindexed correspondence are within-distances in
the time restriction of the original correspondence at the reindexed indices. -/
theorem fDistanceWithin_restrictTime_reindex (C : Correspondence.{u, v} F A) {W : Set ℝ}
    (hW : W ⊆ A) {κ : Type*} (f : κ → ι) (a b : κ) (μ : (F (f a)).ConjugateHeatFlow)
    (ν : (F (f b)).ConjugateHeatFlow) (J : Set ℝ) :
    ((C.reindex f).restrictTime hW).fDistanceWithin a b μ ν J =
      (C.restrictTime hW).fDistanceWithin (f a) (f b) μ ν J :=
  fDistanceWithin_reindex (C := C.restrictTime hW) f

/-- Transport a comparison in the past correspondence of `T` of a time restriction `A₁` of the
correspondence, between conjugate heat flows agreeing with given flows on the truncations, to a
comparison in the truncated correspondence restricted further to an ambient subset `B'` whose
times not after `T` lie in `A₁`. The new exceptional set is the old one inside `B'` together
with the times of `B'` after `T`, and the radius grows by any `δ` whose square bounds the
volume of those later times. The couplings are unchanged. -/
def AdmissibleComparison.toTruncateWindow (C : Correspondence.{u, v} F A) (S : ι → Set ℝ)
    (hS : ∀ i, S i ⊆ I i) {A₁ B B' : Set ℝ} (hA₁ : A₁ ⊆ A) (hB : B ⊆ A) (hB' : B' ⊆ B)
    (hBm : NullMeasurableSet B' volume) {T : ℝ} {i j : ι}
    {ν₁ : ((F i).restrict (inter_subset_left : I i ∩ Iic T ⊆ I i)).ConjugateHeatFlow}
    {ν₂ : ((F j).restrict (inter_subset_left : I j ∩ Iic T ⊆ I j)).ConjugateHeatFlow}
    {μ₁ : ((F i).restrict (hS i)).ConjugateHeatFlow}
    {μ₂ : ((F j).restrict (hS j)).ConjugateHeatFlow}
    (h₁ : ∀ s (hs : s ∈ S i) (hs' : s ∈ I i ∩ Iic T),
      ν₁.probability ⟨s, hs'⟩ = μ₁.probability ⟨s, hs⟩)
    (h₂ : ∀ s (hs : s ∈ S j) (hs' : s ∈ I j ∩ Iic T),
      ν₂.probability ⟨s, hs'⟩ = μ₂.probability ⟨s, hs⟩)
    (hdown : ∀ s ∈ B', s ≤ T → (s ∈ C.times i → s ∈ S i) ∧ (s ∈ C.times j → s ∈ S j))
    (hB'A₁ : ∀ s ∈ B', s ≤ T → s ∈ A₁)
    {J₁ J₂ : Set ℝ} {r δ : ℝ}
    (D : ((C.restrictTime hA₁).past T).AdmissibleComparison i j ν₁ ν₂ J₁ r)
    (hδ : 0 ≤ δ) (hvol : volume (B' ∩ Ioi T) ≤ ENNReal.ofReal (δ ^ 2))
    (hJ : J₂ ⊆ J₁ ∩ B') :
    ((C.truncate S hS hB).restrictTime hB').AdmissibleComparison i j μ₁ μ₂ J₂ (r + δ) := by
  classical
  have hgood (t : ℝ) (ht : t ∈ B' \ (D.exceptional ∩ B' ∪ B' ∩ Ioi T)) :
      t ∈ (A₁ ∩ Iic T) \ D.exceptional := by
    have hT : t ≤ T := not_lt.mp fun h => ht.2 (Or.inr ⟨ht.1, h⟩)
    exact ⟨⟨hB'A₁ t ht.1 hT, hT⟩, fun he => ht.2 (Or.inl ⟨he, ht.1⟩)⟩
  have hdef (t : ℝ) (ht : t ∈ B' \ (D.exceptional ∩ B' ∪ B' ∩ Ioi T)) :
      t ∈ ((C.truncate S hS hB).restrictTime hB').commonTimes i j := by
    have hc := D.defined (hgood t ht)
    have hT : t ≤ T := (hgood t ht).1.2
    exact ⟨⟨⟨⟨hc.1.1.1, (hdown t ht.1 hT).1 hc.1.1.1⟩, hB' ht.1⟩, ht.1⟩,
      ⟨⟨⟨hc.2.1.1, (hdown t ht.1 hT).2 hc.2.1.1⟩, hB' ht.1⟩, ht.1⟩⟩
  exact {
    positive := add_pos_of_pos_of_nonneg D.positive hδ
    exceptional := D.exceptional ∩ B' ∪ B' ∩ Ioi T
    measurable_exceptional :=
      (D.measurable_exceptional.inter hBm).union (hBm.inter measurableSet_Ioi.nullMeasurableSet)
    exceptional_subset := union_subset inter_subset_right inter_subset_left
    retained := fun t ht => by
      obtain ⟨htJ, htB⟩ := hJ ht
      have hr := D.retained htJ
      refine ⟨htB, ?_⟩
      rintro (he | he)
      · exact hr.2 he.1
      · exact not_lt.mpr (mem_Iic.mp hr.1.2) (mem_Ioi.mp he.2)
    defined := hdef
    coupling := fun t => D.coupling ⟨t, hgood t t.2⟩
    isCoupling := fun t => by
      have hc := D.isCoupling ⟨t, hgood t t.2⟩
      have hd := hdef t t.2
      rwa [h₁ t hd.1.1.1.2 _, h₂ t hd.2.1.1.2 _] at hc
    volume_le := by
      calc volume (D.exceptional ∩ B' ∪ B' ∩ Ioi T)
          ≤ volume (D.exceptional ∩ B') + volume (B' ∩ Ioi T) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (r ^ 2) + ENNReal.ofReal (δ ^ 2) :=
          add_le_add ((measure_mono inter_subset_left).trans D.volume_le) hvol
        _ = ENNReal.ofReal (r ^ 2 + δ ^ 2) := (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal ((r + δ) ^ 2) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [D.positive])
    kernel_cost_le := fun s t hst =>
      (D.kernel_cost_le ⟨s, hgood s s.2⟩ ⟨t, hgood t t.2⟩ hst).trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hδ)) }
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Convergence of metric flow pairs on compact time-intervals passes to every subsequence, in
the reindexed correspondence, with the same retained set. -/
theorem ConvergesWithinOnCompacts.comp_strictMono (h : ConvergesWithinOnCompacts P C J)
    {g : ℕ → ℕ} (hg : StrictMono g) :
    ConvergesWithinOnCompacts (fun o => P (o.map g)) (C.reindex (Option.map g)) J := by
  refine (convergesWithinOnCompacts_iff _ _ _).mpr fun a b hab => ?_
  obtain ⟨h1, h2, h3⟩ := (convergesWithinOnCompacts_iff P C J).mp h a b hab
  refine ⟨h1, hg.tendsto_atTop.eventually h2, ?_⟩
  exact (h3.comp hg.tendsto_atTop).congr fun n =>
    (C.fDistanceWithin_restrictTime_reindex _ (Option.map g) (some n) none _ _ _).symm

/-- Journal Theorem 6.18 on compact time-intervals under condition (ii): the retained set lies,
within the limit truncation, at or before a time `T₁` below the terminal time `T∞`, the limit
interval contains `(T₁, T∞)`, and the limit conjugate heat flow has finite first moment after
`T₁`. Then for every compact interval of the limit domain, the truncated flows with the new
conjugate heat flows converge within the correspondence restricted to the limit truncation and
to that interval, uniformly over the part of `J` in it. -/
theorem ConvergesWithinOnCompacts.tendsto_fDistanceWithin_truncate
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithin C S hS μ J₀)
    {T₁ Tf : ℝ} (hT₁ : T₁ < Tf) (hIoo : Ioo T₁ Tf ⊆ I none)
    (hSpast : (P none).times ∩ Iio Tf ⊆ S none) (hSle : S none ⊆ Iic Tf)
    (hJ : J ∩ S none ⊆ Iic T₁)
    (hmom : ∀ t (ht : t ∈ S none), T₁ < t →
      ∃ x₀ : ((P none).flow.restrict (hS none)).Slice ⟨t, ht⟩,
        wassersteinOnePrimal ((μ none).probability ⟨t, ht⟩)
          (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    {a b : ℝ} (hab : Icc a b ⊆ I none) :
    Tendsto (fun n => ((C.truncate S hS (inter_subset_left : A ∩ S none ⊆ A)).restrictTime
      (inter_subset_left : (A ∩ S none) ∩ Icc a b ⊆ A ∩ S none)).fDistanceWithin
        (some n) none (μ (some n)) (μ none) ((J ∩ S none) ∩ Icc a b)) atTop (𝓝 0) := by
  classical
  have hB : NullMeasurableSet ((A ∩ S none) ∩ Icc a b) volume :=
    nullMeasurableSet_inter_inter_of_Iio_subset measurableSet_Icc.nullMeasurableSet
      (h a b hab).1 (measure_mono_null (sdiff_subset_sdiff_left hab) (P none).null_compl)
      hSpast hSle
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e₀, -, he₀, he₀ε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have he₀' : 0 < e₀ := ENNReal.ofReal_pos.mp he₀
  set e : ℝ := e₀ / 2 with he_def
  have he : 0 < e := by positivity
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop (hcon.mono fun _ hn => lt_of_not_ge hn)
  -- Theorem 6.15(a) along the bad subsequence
  obtain ⟨κ₁, hκ₁, N₁, hN₁, htw₁⟩ := hμ.exists_subsequence_ae_strict hns
  -- Lemma 6.3 on compact time-intervals for the pairs along the same subsequence
  obtain ⟨κ₂, hκ₂, E, -, -, -, hEnull, -, -, htw₂⟩ :=
    ConvergesWithinOnCompacts.exists_subsequence_timewise
      (I := fun o => I (o.map (ns ∘ κ₁))) hI (h.comp_strictMono (hns.comp hκ₁))
  -- a time where both convergences are time-wise, close to the terminal time
  set c := max T₁ (Tf - e ^ 2)
  have hc : c < Tf := max_lt hT₁ (by nlinarith)
  set c₁ := (2 * c + Tf) / 3
  set c₂ := (c + 2 * Tf) / 3
  have hcc₁ : c < c₁ := by simp only [c₁]; linarith
  have hc₁₂ : c₁ < c₂ := by simp only [c₁, c₂]; linarith
  have hc₂ : c₂ < Tf := by simp only [c₂]; linarith
  have hT₁c : T₁ ≤ c := le_max_left _ _
  have hwin₀ : Icc c₁ c₂ ⊆ I none := fun t ht =>
    hIoo ⟨hT₁c.trans_lt (hcc₁.trans_le ht.1), ht.2.trans_lt hc₂⟩
  have hZ : volume ((Icc c₁ c₂ \ (P none).times) ∪ (Icc c₁ c₂ \ A) ∪ N₁ ∪ ⋂ N, E N) = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (measure_mono_null (sdiff_subset_sdiff_left hwin₀) (P none).null_compl)
      (h c₁ c₂ hwin₀).1) hN₁) hEnull
  obtain ⟨T, hTc, hTZ⟩ := exists_mem_Ioo_notMem_of_null hc₁₂ hZ
  have hTicc : T ∈ Icc c₁ c₂ := ⟨hTc.1.le, hTc.2.le⟩
  have hcT : c < T := hcc₁.trans hTc.1
  have hTf : T < Tf := hTc.2.trans hc₂
  have hT₁T : T₁ < T := hT₁c.trans_lt hcT
  have hTI : T ∈ I none := hIoo ⟨hT₁T, hTf⟩
  have hTP : T ∈ (P none).times := by
    by_contra hn
    exact hTZ (Or.inl (Or.inl (Or.inl ⟨hTicc, hn⟩)))
  have hTA : T ∈ A := by
    by_contra hn
    exact hTZ (Or.inl (Or.inl (Or.inr ⟨hTicc, hn⟩)))
  have hTS : T ∈ S none := hSpast ⟨hTP, hTf⟩
  obtain ⟨hev₁, hW₁⟩ := htw₁ T ⟨⟨hTS, hTA⟩, fun hn => hTZ (Or.inl (Or.inr hn))⟩
  have hconvT := htw₂ T ⟨hTI, fun hn => hTZ (Or.inr hn)⟩
  -- a window ending at `T` and covering the part of the given interval not after `T`
  obtain ⟨a', ha'I, ha'T, ha'ab⟩ : ∃ a', a' ∈ I none ∧ a' ≤ T ∧ ∀ t ∈ Icc a b, a' ≤ t := by
    by_cases hab' : a ≤ b
    · refine ⟨min a T, ?_, min_le_right _ _, fun t ht => (min_le_left _ _).trans ht.1⟩
      rcases min_choice a T with hm | hm <;> rw [hm]
      exacts [hab ⟨le_rfl, hab'⟩, hTI]
    · exact ⟨T, hTI, le_rfl, fun t ht => absurd (ht.1.trans ht.2) hab'⟩
  have hwin : Icc a' T ⊆ I none := hI.out ha'I hTI
  obtain ⟨-, hconvT₁, hconvT₂⟩ := hconvT a' T hwin
  -- the further subsequence and a shift putting the time in every embedding domain
  have hκ₂t := hκ₂.tendsto_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hκ₂t.eventually hev₁).and hconvT₁)
  let g' : ℕ → ℕ := fun k => ns (κ₁ (κ₂ (k + N₀)))
  have hshift : Tendsto (fun k => κ₂ (k + N₀)) atTop atTop :=
    hκ₂t.comp (tendsto_add_atTop_nat N₀)
  have hJA (t : ℝ) (ht : t ∈ J ∩ Icc a' T) : t ∈ A :=
    C.subset_ambient none (((hN₀ N₀ le_rfl).2.2 ⟨Or.inl ht.1, ht.2⟩).2)
  let CW := C.restrictTime (inter_subset_left : A ∩ Icc a' T ⊆ A)
  let C' := CW.reindex (Option.map g')
  have hTW : T ∈ A ∩ Icc a' T := ⟨hTA, ha'T, le_rfl⟩
  have hT' : ∀ o : Option ℕ, T ∈ C'.times o := by
    rintro (_ | k)
    · exact ⟨((hN₀ N₀ le_rfl).2.2 ⟨Or.inr rfl, ha'T, le_rfl⟩).2, hTW⟩
    · exact ⟨(hN₀ (k + N₀) le_add_self).1.2.1, hTW⟩
  have hTS' : ∀ o : Option ℕ, T ∈ S (o.map g') := by
    rintro (_ | k)
    · exact hTS
    · exact (hN₀ (k + N₀) le_add_self).1.1
  let μ' : ∀ o : Option ℕ,
      ProbabilityMeasure ((P (o.map g')).flow.Slice ⟨T, C'.subset_domain o (hT' o)⟩) :=
    fun o => (μ (o.map g')).probability ⟨T, hTS' o⟩
  have hμ' : C'.StrictlyConvergesWithin hT' μ' := by
    rw [StrictlyConvergesWithin, ENNReal.tendsto_nhds_zero]
    intro δ hδ
    filter_upwards [hshift.eventually (hW₁ δ hδ)] with k hk
    exact hk (hTS' (some k)) hTS ⟨(hT' (some k)).1, (hT' none).1⟩
  have hlim' : Tendsto (fun k => C'.fDistanceWithin (some k) none (P ((some k).map g')).conjugate
      (P none).conjugate ((J ∪ {T}) ∩ Icc a' T)) atTop (𝓝 0) := by
    refine (hconvT₂.comp (tendsto_add_atTop_nat N₀)).congr fun k => ?_
    simp only [Function.comp_apply]
    rw [fDistanceWithin_restrictTime_reindex, fDistanceWithin_restrictTime_reindex,
      fDistanceWithin_reindex]
    rfl
  obtain ⟨x₀, hx₀⟩ := hmom T hTS hT₁T
  have h617 := C'.tendsto_fDistanceWithin_terminalFlow
    (fun o : Option ℕ => (P (o.map g')).conjugate) hT'
    (⟨Or.inr rfl, ha'T, le_rfl⟩ : T ∈ (J ∪ {T}) ∩ Icc a' T) ((P none).fullSupport _) hlim' μ'
    hμ' (x₀ := x₀) hx₀
  obtain ⟨k, hk⟩ := (h617.eventually_lt_const (ENNReal.ofReal_pos.mpr he)).exists
  obtain ⟨r, ⟨D⟩, hr⟩ := MetricFlow.Correspondence.fDistanceWithin_lt_iff.mp hk
  have hre : r < e := (ENNReal.ofReal_lt_ofReal_iff he).mp hr
  have D₀ : ((CW.past T).reindex (Option.map g')).AdmissibleComparison (some k) none
      (C'.terminalFlow hT' μ' (some k)) (C'.terminalFlow hT' μ' none)
      (((J ∪ {T}) ∩ Icc a' T) ∩ Iic T) r := D
  let D' := AdmissibleComparison.ofReindex (Option.map g') D₀
  have hvol : volume (((A ∩ S none) ∩ Icc a b) ∩ Ioi T) ≤ ENNReal.ofReal (e ^ 2) := by
    calc volume (((A ∩ S none) ∩ Icc a b) ∩ Ioi T) ≤ volume (Ioc T Tf) :=
          measure_mono fun t ht => ⟨ht.2, hSle ht.1.1.2⟩
      _ = ENNReal.ofReal (Tf - T) := Real.volume_Ioc
      _ ≤ ENNReal.ofReal (e ^ 2) := ENNReal.ofReal_le_ofReal (by
          have := (le_max_right T₁ (Tf - e ^ 2)).trans_lt hcT
          linarith)
  let D'' := AdmissibleComparison.toTruncateWindow C S hS (A₁ := A ∩ Icc a' T)
    inter_subset_left inter_subset_left
    (inter_subset_left : (A ∩ S none) ∩ Icc a b ⊆ A ∩ S none)
    hB (T := T)
    (i := some (g' k)) (j := none) (μ₁ := μ (some (g' k))) (μ₂ := μ none)
    (J₂ := (J ∩ S none) ∩ Icc a b)
    (fun s hs hs' => conjugateFlowFrom_probability_eq _ _ _ (hTS' (some k)) _ _ hs hs')
    (fun s hs hs' => conjugateFlowFrom_probability_eq _ _ _ hTS _ _ hs hs')
    (fun s hs hsT => ⟨fun hc => hdown _ s (C.subset_domain _ hc) T (hTS' (some k)) hsT,
      fun _ => hs.1.2⟩)
    (fun s hs hsT => ⟨hs.1.1, ha'ab s hs.2, hsT⟩)
    D' he.le hvol (fun t ht => by
      have htT : t ≤ T := (mem_Iic.mp (hJ ht.1)).trans hT₁T.le
      have htW : t ∈ Icc a' T := ⟨ha'ab t ht.2, htT⟩
      exact ⟨⟨⟨Or.inl ht.1.1, htW⟩, htT⟩, ⟨hJA t ⟨ht.1.1, htW⟩, ht.1.2⟩, ht.2⟩)
  have hfinal := MetricFlow.Correspondence.fDistanceWithin_le_of_comparison D''
  have hlt : ENNReal.ofReal (r + e) < ε := by
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) he₀ε
    rw [he_def] at hre ⊢
    linarith
  exact (hbad (κ₁ (κ₂ (k + N₀)))).not_ge (hfinal.trans hlt.le)
/-- Journal Theorem 6.18 on compact time-intervals, the time-wise clause under condition (ii):
at any time of the limit truncation before the terminal time at which the convergence of the
pairs on compact time-intervals is time-wise, the convergence of the truncated flows with the new
conjugate heat flows on every compact interval is time-wise too. -/
theorem ConvergesWithinOnCompacts.tendsto_fDistanceWithin_truncate_timewise {t : ℝ}
    (h : ConvergesWithinOnCompacts P C (J ∪ {t})) (hI : (I none).OrdConnected)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithin C S hS μ J₀)
    {T₁ Tf : ℝ} (hT₁ : T₁ < Tf) (htf : t < Tf) (hIoo : Ioo T₁ Tf ⊆ I none)
    (hSpast : (P none).times ∩ Iio Tf ⊆ S none) (hSle : S none ⊆ Iic Tf)
    (hJ : J ∩ S none ⊆ Iic T₁)
    (hmom : ∀ s (hs : s ∈ S none), T₁ < s →
      ∃ x₀ : ((P none).flow.restrict (hS none)).Slice ⟨s, hs⟩,
        wassersteinOnePrimal ((μ none).probability ⟨s, hs⟩)
          (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    {a b : ℝ} (hab : Icc a b ⊆ I none) :
    Tendsto (fun n => ((C.truncate S hS (inter_subset_left : A ∩ S none ⊆ A)).restrictTime
      (inter_subset_left : (A ∩ S none) ∩ Icc a b ⊆ A ∩ S none)).fDistanceWithin
        (some n) none (μ (some n)) (μ none) (((J ∪ {t}) ∩ S none) ∩ Icc a b)) atTop (𝓝 0) := by
  refine h.tendsto_fDistanceWithin_truncate hI hS hdown hμ (T₁ := max T₁ t) (max_lt hT₁ htf)
    (fun s hs => hIoo ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩) hSpast hSle ?_
    (fun s hs hs₁ => hmom s hs ((le_max_left _ _).trans_lt hs₁)) hab
  rintro s ⟨hs | hs, hsS⟩
  · exact mem_Iic.mpr ((mem_Iic.mp (hJ ⟨hs, hsS⟩)).trans (le_max_left _ _))
  · rw [mem_singleton_iff.mp hs]
    exact mem_Iic.mpr (le_max_right _ _)

/-- Journal Theorem 6.18 on compact time-intervals under condition (i): the terminal time of the
limit truncation is its greatest time, lies in `J`, the convergence of the conjugate heat flows
is time-wise there, and the limit conjugate heat flow has finite first moment there. Then for
every compact interval of the limit domain, the truncated flows with the new conjugate heat
flows converge within the correspondence restricted to the limit truncation and to that
interval, uniformly over the part of `J` in it. -/
theorem ConvergesWithinOnCompacts.tendsto_fDistanceWithin_truncate_of_terminal
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithin C S hS μ J₀) {Tf : ℝ} (hTf : Tf ∈ S none)
    (hTfJ : Tf ∈ J) (hTfJ₀ : Tf ∈ J₀) (hSle : S none ⊆ Iic Tf)
    {x₀ : ((P none).flow.restrict (hS none)).Slice ⟨Tf, hTf⟩}
    (hmom : wassersteinOnePrimal ((μ none).probability ⟨Tf, hTf⟩)
      (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    {a b : ℝ} (hab : Icc a b ⊆ I none) :
    Tendsto (fun n => ((C.truncate S hS (inter_subset_left : A ∩ S none ⊆ A)).restrictTime
      (inter_subset_left : (A ∩ S none) ∩ Icc a b ⊆ A ∩ S none)).fDistanceWithin
        (some n) none (μ (some n)) (μ none) ((J ∩ S none) ∩ Icc a b)) atTop (𝓝 0) := by
  classical
  have hB : NullMeasurableSet ((A ∩ S none) ∩ Icc a b) volume :=
    nullMeasurableSet_inter_inter_of_Iio_subset measurableSet_Icc.nullMeasurableSet
      (h a b hab).1 (measure_mono_null (sdiff_subset_sdiff_left hab) (P none).null_compl)
      (fun s hs => hdown none s hs.1 Tf hTf (le_of_lt hs.2)) hSle
  have hTfI : Tf ∈ I none := (P none).subset (hS none hTf)
  obtain ⟨a', ha'I, ha'T, ha'ab⟩ : ∃ a', a' ∈ I none ∧ a' ≤ Tf ∧ ∀ t ∈ Icc a b, a' ≤ t := by
    by_cases hab' : a ≤ b
    · refine ⟨min a Tf, ?_, min_le_right _ _, fun t ht => (min_le_left _ _).trans ht.1⟩
      rcases min_choice a Tf with hm | hm <;> rw [hm]
      exacts [hab ⟨le_rfl, hab'⟩, hTfI]
    · exact ⟨Tf, hTfI, le_rfl, fun t ht => absurd (ht.1.trans ht.2) hab'⟩
  have hwin : Icc a' Tf ⊆ I none := hI.out ha'I hTfI
  obtain ⟨-, hwinev, hwinlim⟩ := h a' Tf hwin
  have hTfW : Tf ∈ J ∩ Icc a' Tf := ⟨hTfJ, ha'T, le_rfl⟩
  obtain ⟨hev, hW⟩ := hμ.eventually_wassersteinOnePrimal_le hTfJ₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev.and hwinev)
  have hJA (t : ℝ) (ht : t ∈ J ∩ Icc a' Tf) : t ∈ C.times none := ((hN₀ N₀ le_rfl).2.2 ht).2
  let g' : ℕ → ℕ := fun k => k + N₀
  let CW := C.restrictTime (inter_subset_left : A ∩ Icc a' Tf ⊆ A)
  let C' := CW.reindex (Option.map g')
  have hTW : Tf ∈ A ∩ Icc a' Tf := ⟨C.subset_ambient none (hJA Tf hTfW), ha'T, le_rfl⟩
  have hT' : ∀ o : Option ℕ, Tf ∈ C'.times o := by
    rintro (_ | k)
    · exact ⟨hJA Tf hTfW, hTW⟩
    · exact ⟨(hN₀ (k + N₀) le_add_self).1.2.1, hTW⟩
  have hTS' : ∀ o : Option ℕ, Tf ∈ S (o.map g') := by
    rintro (_ | k)
    · exact hTf
    · exact (hN₀ (k + N₀) le_add_self).1.1
  let μ' : ∀ o : Option ℕ,
      ProbabilityMeasure ((P (o.map g')).flow.Slice ⟨Tf, C'.subset_domain o (hT' o)⟩) :=
    fun o => (μ (o.map g')).probability ⟨Tf, hTS' o⟩
  have hμ' : C'.StrictlyConvergesWithin hT' μ' := by
    rw [StrictlyConvergesWithin, ENNReal.tendsto_nhds_zero]
    intro δ hδ
    filter_upwards [(tendsto_add_atTop_nat N₀).eventually (hW δ hδ)] with k hk
    exact hk (hTS' (some k)) hTf ⟨(hT' (some k)).1, (hT' none).1⟩
  have hlim' : Tendsto (fun k => C'.fDistanceWithin (some k) none (P ((some k).map g')).conjugate
      (P none).conjugate (J ∩ Icc a' Tf)) atTop (𝓝 0) :=
    (hwinlim.comp (tendsto_add_atTop_nat N₀)).congr fun k =>
      (MetricFlow.Correspondence.fDistanceWithin_reindex (Option.map g')).symm
  have h617 := C'.tendsto_fDistanceWithin_terminalFlow
    (fun o : Option ℕ => (P (o.map g')).conjugate) hT' hTfW ((P none).fullSupport _) hlim' μ'
    hμ' (x₀ := x₀) hmom
  have hvol : volume (((A ∩ S none) ∩ Icc a b) ∩ Ioi Tf) ≤ ENNReal.ofReal (0 ^ 2) := by
    rw [show ((A ∩ S none) ∩ Icc a b) ∩ Ioi Tf = ∅ from eq_empty_of_forall_notMem fun t ht =>
      not_lt.mpr (mem_Iic.mp (hSle ht.1.1.2)) (mem_Ioi.mp ht.2), measure_empty]
    exact zero_le
  have hle (k : ℕ) : ((C.truncate S hS (inter_subset_left : A ∩ S none ⊆ A)).restrictTime
      (inter_subset_left : (A ∩ S none) ∩ Icc a b ⊆ A ∩ S none)).fDistanceWithin
        (some (k + N₀)) none (μ (some (k + N₀))) (μ none) ((J ∩ S none) ∩ Icc a b) ≤
      (C'.past Tf).fDistanceWithin (some k) none (C'.terminalFlow hT' μ' (some k))
        (C'.terminalFlow hT' μ' none) ((J ∩ Icc a' Tf) ∩ Iic Tf) := by
    refine MetricFlow.Correspondence.le_fDistanceWithin fun r D => ?_
    have D₀ : ((CW.past Tf).reindex (Option.map g')).AdmissibleComparison (some k) none
        (C'.terminalFlow hT' μ' (some k)) (C'.terminalFlow hT' μ' none)
        ((J ∩ Icc a' Tf) ∩ Iic Tf) r := D
    let D'' := AdmissibleComparison.toTruncateWindow C S hS (A₁ := A ∩ Icc a' Tf)
      inter_subset_left inter_subset_left
      (inter_subset_left : (A ∩ S none) ∩ Icc a b ⊆ A ∩ S none)
      hB (T := Tf)
      (i := some (g' k)) (j := none) (μ₁ := μ (some (g' k))) (μ₂ := μ none)
      (J₂ := (J ∩ S none) ∩ Icc a b)
      (fun s hs hs' => conjugateFlowFrom_probability_eq _ _ _ (hTS' (some k)) _ _ hs hs')
      (fun s hs hs' => conjugateFlowFrom_probability_eq _ _ _ hTf _ _ hs hs')
      (fun s hs hsT => ⟨fun hc => hdown _ s (C.subset_domain _ hc) Tf (hTS' (some k)) hsT,
        fun _ => hs.1.2⟩)
      (fun s hs hsT => ⟨hs.1.1, ha'ab s hs.2, hsT⟩)
      (AdmissibleComparison.ofReindex (Option.map g') D₀) le_rfl hvol (fun t ht => by
        have htW : t ∈ Icc a' Tf := ⟨ha'ab t ht.2, hSle ht.1.2⟩
        exact ⟨⟨⟨ht.1.1, htW⟩, hSle ht.1.2⟩,
          ⟨C.subset_ambient none (hJA t ⟨ht.1.1, htW⟩), ht.1.2⟩, ht.2⟩)
    have hD := MetricFlow.Correspondence.fDistanceWithin_le_of_comparison D''
    rw [add_zero] at hD
    exact hD
  exact (tendsto_add_atTop_iff_nat N₀).mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h617 (fun _ => zero_le) hle)
end Bamler.MetricFlowPair
