/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointedPastConvergence
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact
import RicciFlow.Bamler.MetricFlow.ConjugateFlowHullPoint
/-! # Convergence of pointed past pairs
Journal Section 6.8, the argument before Theorem 6.24. Let metric flow pairs over an interval
limit domain converge within a correspondence on compact time-intervals, all flows being
H-concentrated for one `H`, and let `t∞` be an actual time of every pair. For a point `x∞` of the
limit slice at `t∞`, journal Theorem 6.19 gives points `xᵢ` of the source slices at `t∞` converging
to `x∞` within the correspondence, and journal Theorem 6.18 (ii) gives convergence of the pairs
`(𝒳ⁱ_{≤ t∞}, ν_{xᵢ})` of the pasts of these points. Here this is proved in the form used for tangent
flows: on every window `[t∞ - S, t∞]` of the limit domain, the pointed past pairs
`MetricFlow.pointedPastPair` restricted to the window converge in the intrinsic distance.

Two adaptations of the existing theorems are needed:
* the conjugate heat flows of Theorem 6.19 converge on the compact intervals of a hull, not on the
  whole open pasts, so Theorem 6.18 (ii) is reproved with this hypothesis; its proof only uses the
  conjugate heat flows on one compact window close to the terminal time for each error;
* Theorem 6.18 compares the kernel flows on the original flows, and the support transport of
  `PointedPastConvergence` turns this into a comparison of the pointed past pairs.

The pairs of the past of points of metric flow PAIRS are taken over the closed pasts of their
ORIGINAL AMBIENT time sets (`MetricFlowPair.pointedPast`), whose actual times are conull but need
not contain any interval; `exists_tendsto_fDistance_pointedPast` needs windows only in the limit
ambient time set. The earlier form `exists_tendsto_fDistance_pointedPastPair`, for the pointed
past pairs of the flows over their actual times, needs windows of actual times.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
noncomputable section

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Journal Theorem 6.18 on compact time-intervals under condition (ii), with the new conjugate
heat flows converging only on the compact intervals of a hull `K` containing an interval
`(T₁, T∞)` before the terminal time, as for the conjugate heat flows of points in journal
Definition 6.10 and Theorem 6.19. Then for every compact interval of the limit domain, the
truncated flows with the new conjugate heat flows converge within the correspondence restricted
to the limit truncation and to that interval, uniformly over the part of `J` in it. No
measurability of the restricted ambient time set is assumed: its part in the interval is
null-measurable by the convergence of the pairs. -/
theorem ConvergesWithinOnCompacts.tendsto_fDistanceWithin_truncate_of_hull
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    {K : Set ℝ} (hμ : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J₀ K)
    {T₁ Tf : ℝ} (hT₁ : T₁ < Tf) (hIoo : Ioo T₁ Tf ⊆ I none) (hK : Ioo T₁ Tf ⊆ K)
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
  -- a compact window of the hull close to the terminal time
  set c := max T₁ (Tf - e ^ 2)
  have hc : c < Tf := max_lt hT₁ (by nlinarith)
  set c₁ := (2 * c + Tf) / 3
  set c₂ := (c + 2 * Tf) / 3
  have hcc₁ : c < c₁ := by simp only [c₁]; linarith
  have hc₁₂ : c₁ < c₂ := by simp only [c₁, c₂]; linarith
  have hc₂ : c₂ < Tf := by simp only [c₂]; linarith
  have hT₁c : T₁ ≤ c := le_max_left _ _
  have hwinK : Icc c₁ c₂ ⊆ Ioo T₁ Tf := fun t ht =>
    ⟨hT₁c.trans_lt (hcc₁.trans_le ht.1), ht.2.trans_lt hc₂⟩
  -- Theorem 6.15(a) on that window along the bad subsequence
  obtain ⟨κ₁, hκ₁, N₁, hN₁, htw₁⟩ := (hμ c₁ c₂ (hwinK.trans hK)).exists_subsequence_ae_strict hns
  -- Lemma 6.3 on compact time-intervals for the pairs along the same subsequence
  obtain ⟨κ₂, hκ₂, E, -, -, -, hEnull, -, -, htw₂⟩ :=
    ConvergesWithinOnCompacts.exists_subsequence_timewise
      (I := fun o => I (o.map (ns ∘ κ₁))) hI (h.comp_strictMono (hns.comp hκ₁))
  -- a time where both convergences are time-wise, close to the terminal time
  have hwin₀ : Icc c₁ c₂ ⊆ I none := hwinK.trans hIoo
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
  have hTA' : T ∈ A ∩ Icc c₁ c₂ := ⟨hTA, hTicc⟩
  obtain ⟨hev₁, hW₁⟩ := htw₁ T ⟨⟨hTS, hTA'⟩, fun hn => hTZ (Or.inl (Or.inr hn))⟩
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
    · exact ⟨(hN₀ (k + N₀) le_add_self).1.2.1.1, hTW⟩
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
    exact hk (hTS' (some k)) hTS ⟨⟨(hT' (some k)).1, hTA'⟩, ⟨(hT' none).1, hTA'⟩⟩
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

/-- The window part of the ambient times of the limit open past is measurable, when the window
lies in the limit time domain and its complement in the ambient time set is null. -/
theorem nullMeasurableSet_ambient_past_inter_Icc {T a b : ℝ} (hab : Icc a b ⊆ (P none).times)
    (hA : volume (Icc a b \ A) = 0) :
    NullMeasurableSet ((A ∩ ((P none).times ∩ Iio T)) ∩ Icc a b) volume := by
  have he : (A ∩ ((P none).times ∩ Iio T)) ∩ Icc a b = (Icc a b ∩ Iio T) \ (Icc a b \ A) := by
    ext s
    simp only [mem_inter_iff, Set.mem_sdiff, mem_Iio]
    constructor
    · rintro ⟨⟨hA', -, hT⟩, hs⟩
      exact ⟨⟨hs, hT⟩, fun h => h.2 hA'⟩
    · rintro ⟨⟨hs, hT⟩, hn⟩
      exact ⟨⟨not_not.mp fun h => hn ⟨hs, h⟩, hab hs, hT⟩, hs⟩
  rw [he]
  exact (measurableSet_Icc.inter measurableSet_Iio).nullMeasurableSet.diff
    (NullMeasurableSet.of_null hA)

/-- **Pointed past pairs converge** (journal Section 6.8, before Theorem 6.24, by journal Theorems
6.19 and 6.18 (ii)). Let metric flow pairs over an interval limit domain converge within a
correspondence on compact time-intervals, uniformly over `J`, all flows being H-concentrated for
one `H`, and let `t` be an actual time of every pair. Every point `x` of the limit slice at `t` is
the limit within the correspondence of points `xs` of the source slices at `t` (on the compact
intervals of `I none ∩ (-∞, t)`), and for every window `[a, t]` of the limit time domain with
`a < t` that eventually lies in the source time domains, the pointed past pairs of the points
`xs`, restricted to the window, converge to the pointed past pair of `x` in the intrinsic
distance. -/
theorem ConvergesWithinOnCompacts.exists_tendsto_fDistance_pointedPastPair
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t : ℝ} (ht : ∀ o, t ∈ (P o).times)
    (x : (P none).flow.Slice ⟨t, ht none⟩) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J (I none ∩ Iio t) ∧
      ∀ a < t, ∀ ha : Icc a t ⊆ (P none).times,
        (∀ᶠ n in atTop, Icc a t ⊆ (P (some n)).times) → ∀ ε : ℝ≥0∞, 0 < ε →
          ∀ᶠ n in atTop, ∃ hn : Icc a t ⊆ (P (some n)).times ∩ Iic t,
            fDistance (((P (some n)).flow.pointedPastPair ⟨t, ht (some n)⟩ (xs (some n))).restrict
                hn)
              (((P none).flow.pointedPastPair ⟨t, ht none⟩ x).restrict
                fun _ hs => ⟨ha hs, hs.2⟩) ∅ < ε := by
  obtain ⟨xs, hxs, hpt⟩ := h.exists_pointConvergesWithinIn (fun _ => t) ht hI hH
    tendsto_const_nhds x
  refine ⟨xs, hxs, hpt, fun a hat ha hev ε hε => ?_⟩
  subst hxs
  let S : Option ℕ → Set ℝ := fun o => (P o).times ∩ Iio t
  have hS : ∀ o, S o ⊆ (P o).times := fun _ => inter_subset_left
  let μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow := fun o =>
    (P o).flow.kernelFlowFrom ⟨t, ht o⟩ (xs o) inter_subset_left fun _ hs => hs.2.le
  have hμ : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J (I none ∩ Iio t) :=
    hpt.2.congr_flows fun o => conjugateFlowFrom_dirac _ _ _ _ _
  have hab : Icc a t ⊆ I none := ha.trans (P none).subset
  have hIoo : Ioo a t ⊆ I none := Ioo_subset_Icc_self.trans hab
  have hA : volume (Icc a t \ A) = 0 := (h a t hab).1
  have hlim := (h.mono (empty_subset J)).tendsto_fDistanceWithin_truncate_of_hull hI hS
    (fun _ _ hs _ ht' hst => ⟨hs, hst.trans_lt ht'.2⟩) hμ hat hIoo
    (fun s hs => ⟨hIoo hs, hs.2⟩) subset_rfl (fun _ hs => mem_Iic.mpr (le_of_lt hs.2))
    (fun _ hs => absurd hs.1 (notMem_empty _))
    (fun s hs _ => by
      obtain ⟨z, hz⟩ := (P none).flow.exists_isHCenter (hH none) ⟨s, hs.1⟩ ⟨t, ht none⟩
        hs.2.le (xs none)
      refine ⟨z, ?_⟩
      rw [wassersteinOnePrimal_comm]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((P none).flow.wassersteinOnePrimal_le_of_isHCenter _ _ _ hz))
    hab
  filter_upwards [hev, hlim.eventually_lt_const hε] with n hn hd
  refine ⟨fun _ hs => ⟨hn hs, hs.2⟩, ?_⟩
  have hnull : volume (Icc a t \ ((A ∩ S none) ∩ Icc a t)) = 0 := by
    refine measure_mono_null (fun s hs => ?_) (measure_union_null hA (measure_singleton t))
    by_cases hsA : s ∈ A
    · refine Or.inr (le_antisymm hs.1.2 (not_lt.mp fun hst => hs.2 ?_))
      exact ⟨⟨hsA, ha hs.1, hst⟩, hs.1⟩
    · exact Or.inl ⟨hs.1, hsA⟩
  refine lt_of_le_of_lt ?_ hd
  refine (fDistance_mono_retained _ _
    (empty_subset (((∅ ∩ S none) ∩ Icc a t) ∩ Icc a t))).trans ?_
  exact Correspondence.fDistance_pointedPastPair_restrict_le
    (t₀ := fun o => (⟨t, ht o⟩ : (P o).times)) (fun o => xs o)
    ((C.truncate S hS (inter_subset_left : A ∩ S none ⊆ A)).restrictTime
      (inter_subset_left : (A ∩ S none) ∩ Icc a t ⊆ A ∩ S none)) (some n) none _ _
    measurableSet_Icc.nullMeasurableSet hnull _

/-- The window part of the ambient times of the limit open past is null-measurable, when the
window lies in the limit AMBIENT time set and its complement in the ambient time set of the
correspondence is null. -/
theorem nullMeasurableSet_ambient_past_inter_Icc_of_ambient {T a b : ℝ}
    (hab : Icc a b ⊆ I none) (hA : volume (Icc a b \ A) = 0) :
    NullMeasurableSet ((A ∩ ((P none).times ∩ Iio T)) ∩ Icc a b) volume := by
  have he : (A ∩ ((P none).times ∩ Iio T)) ∩ Icc a b =
      (Icc a b ∩ Iio T) \ ((Icc a b \ A) ∪ (Icc a b \ (P none).times)) := by
    ext s
    simp only [mem_inter_iff, Set.mem_sdiff, mem_union, mem_Iio]
    constructor
    · rintro ⟨⟨hA', hP, hT⟩, hs⟩
      exact ⟨⟨hs, hT⟩, fun h => h.elim (fun h => h.2 hA') fun h => h.2 hP⟩
    · rintro ⟨⟨hs, hT⟩, hn⟩
      exact ⟨⟨not_not.mp fun h => hn (Or.inl ⟨hs, h⟩),
        not_not.mp fun h => hn (Or.inr ⟨hs, h⟩), hT⟩, hs⟩
  rw [he]
  refine (measurableSet_Icc.inter measurableSet_Iio).nullMeasurableSet.diff
    (NullMeasurableSet.of_null (measure_union_null hA ?_))
  exact measure_mono_null (sdiff_subset_sdiff_left hab) (P none).null_compl

/-- **Pairs of the past converge** (journal Section 6.8, before Theorem 6.24, by journal
Theorems 6.19 and 6.18 (ii)), for the pairs of the past `MetricFlowPair.pointedPast` over the
closed pasts of the ORIGINAL AMBIENT time sets. Let metric flow pairs over an interval limit
domain converge within a correspondence on compact time-intervals, uniformly over `J`, all flows
being H-concentrated for one `H`, and let `t` be an actual time of every pair. Every point `x` of
the limit slice at `t` is the limit within the correspondence of points `xs` of the source slices
at `t` (on the compact intervals of `I none ∩ (-∞, t)`), and for every window `[a, t]` of the
limit AMBIENT time set with `a < t`, the window eventually lies in the source ambient time sets
and the pairs of the past of the points `xs`, restricted to the window, converge to the pair of
the past of `x` in the intrinsic distance. The actual times need not contain any interval. -/
theorem ConvergesWithinOnCompacts.exists_tendsto_fDistance_pointedPast
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t : ℝ} (ht : ∀ o, t ∈ (P o).times)
    (x : (P none).flow.Slice ⟨t, ht none⟩) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J (I none ∩ Iio t) ∧
      ∀ a < t, ∀ ha : Icc a t ⊆ I none, ∀ ε : ℝ≥0∞, 0 < ε →
        ∀ᶠ n in atTop, ∃ hn : Icc a t ⊆ I (some n) ∩ Iic t,
          fDistance (((P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))).restrict hn)
            (((P none).pointedPast ⟨t, ht none⟩ x).restrict fun _ hs => ⟨ha hs, hs.2⟩) ∅ <
            ε := by
  obtain ⟨xs, hxs, hpt⟩ := h.exists_pointConvergesWithinIn (fun _ => t) ht hI hH
    tendsto_const_nhds x
  refine ⟨xs, hxs, hpt, fun a hat ha ε hε => ?_⟩
  subst hxs
  let S : Option ℕ → Set ℝ := fun o => (P o).times ∩ Iio t
  have hS : ∀ o, S o ⊆ (P o).times := fun _ => inter_subset_left
  let μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow := fun o =>
    (P o).flow.kernelFlowFrom ⟨t, ht o⟩ (xs o) inter_subset_left fun _ hs => hs.2.le
  have hμ : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J (I none ∩ Iio t) :=
    hpt.2.congr_flows fun o => conjugateFlowFrom_dirac _ _ _ _ _
  have hIoo : Ioo a t ⊆ I none := Ioo_subset_Icc_self.trans ha
  have hA : volume (Icc a t \ A) = 0 := (h a t ha).1
  have hlim := (h.mono (empty_subset J)).tendsto_fDistanceWithin_truncate_of_hull hI hS
    (fun _ _ hs _ ht' hst => ⟨hs, hst.trans_lt ht'.2⟩) hμ hat hIoo
    (fun s hs => ⟨hIoo hs, hs.2⟩) subset_rfl (fun _ hs => mem_Iic.mpr (le_of_lt hs.2))
    (fun _ hs => absurd hs.1 (notMem_empty _))
    (fun s hs _ => by
      obtain ⟨z, hz⟩ := (P none).flow.exists_isHCenter (hH none) ⟨s, hs.1⟩ ⟨t, ht none⟩
        hs.2.le (xs none)
      refine ⟨z, ?_⟩
      rw [wassersteinOnePrimal_comm]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((P none).flow.wassersteinOnePrimal_le_of_isHCenter _ _ _ hz))
    ha
  filter_upwards [(h a t ha).2.1, hlim.eventually_lt_const hε] with n hn hd
  refine ⟨fun _ hs => ⟨hn.1 hs, hs.2⟩, ?_⟩
  have hnull : volume (Icc a t \ ((A ∩ S none) ∩ Icc a t)) = 0 := by
    refine measure_mono_null (fun s hs => ?_) (measure_union_null (measure_union_null hA
      (measure_mono_null (sdiff_subset_sdiff_left ha) (P none).null_compl))
      (measure_singleton t))
    by_cases hsA : s ∈ A
    · by_cases hsP : s ∈ (P none).times
      · refine Or.inr (le_antisymm hs.1.2 (not_lt.mp fun hst => hs.2 ?_))
        exact ⟨⟨hsA, hsP, hst⟩, hs.1⟩
      · exact Or.inl (Or.inr ⟨hs.1, hsP⟩)
    · exact Or.inl (Or.inl ⟨hs.1, hsA⟩)
  refine lt_of_le_of_lt ?_ hd
  refine (fDistance_mono_retained _ _
    (empty_subset (((∅ ∩ S none) ∩ Icc a t) ∩ Icc a t))).trans ?_
  exact Correspondence.fDistance_pointedPastPairIn_restrict_le
    (t₀ := fun o => (⟨t, ht o⟩ : (P o).times)) (fun o => xs o) (fun o => (P o).subset)
    (fun o => (P o).null_compl)
    ((C.truncate S hS (inter_subset_left : A ∩ S none ⊆ A)).restrictTime
      (inter_subset_left : (A ∩ S none) ∩ Icc a t ⊆ A ∩ S none)) (some n) none _ _
    measurableSet_Icc.nullMeasurableSet hnull _

end Bamler.MetricFlowPair
