/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowWeakConvergence
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact
import RicciFlow.Bamler.MetricFlow.PointRepresentation
/-! # Theorem 6.15(b) on compact time-intervals

Journal Theorem 6.15(b), the weak-convergence assertion and the finite-first-moment assertion at a
single time, for metric flow pairs converging within a correspondence on compact time-intervals
(`ConvergesWithinOnCompacts`, the form of the standing assumption `Setting.converges` of
Section 9.4) and conjugate heat flows converging on the compact intervals of a hull
(`ConjugateFlowConvergesWithinOnCompactsIn`, which contains the literal compact clause of journal
Definition 6.7).

The statements are qualified as the whole-domain statements
`ConvergesWithin.tendsto_integral_of_conjugateFlowConvergesWithin` and
`ConvergesWithin.conjugateFlowConvergesWithin_of_moments` are: the time `t₀` is not a greatest
time of the limit truncation, since the conjugate flows are assumed to converge on a window
`[t₀, b]` with `t₀ < b`. The printed weak-convergence assertion fails at a greatest limit time
(the instantaneous-collapse example with alternating final points, `ConvergenceWithinExamples`).

The proofs only use the pairs through convergence on compact windows (`ConvergesWithinOnWindows`)
and journal Lemma 6.3 along subsequences in the window form (`HasTimewiseSubsequences`), which
both whole-domain convergence and convergence on compact time-intervals imply. The common step
`ConvergesWithinOnWindows.exists_timewise_window` passes to a subsequence and finds a later time
`T` at which the conjugate flows converge strictly and the pairs converge on `[t₀, T]` uniformly
over `(J ∪ {T}) ∩ [t₀, T]`; Theorem 6.13 then runs in the correspondence restricted to `[t₀, T]`.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Inside a window `[t₀, b]` of the limit interval on which the pairs converge, the ambient times
of a limit truncation containing the actual limit times of the window have positive volume after
`t₀`. -/
theorem ConvergesWithinOnWindows.volume_window_ne_zero (h : ConvergesWithinOnWindows P C J)
    {S : Option ℕ → Set ℝ} {t₀ b : ℝ} (ht₀b : t₀ < b) (hab : Icc t₀ b ⊆ I none)
    (hSpast : (P none).times ∩ Icc t₀ b ⊆ S none) :
    volume ((S none ∩ (A ∩ Icc t₀ b)) ∩ Ioo t₀ b) ≠ 0 := by
  have hsub : Ioo t₀ b \ ((Icc t₀ b \ (P none).times) ∪ (Icc t₀ b \ A)) ⊆
      (S none ∩ (A ∩ Icc t₀ b)) ∩ Ioo t₀ b := by
    intro t ⟨ht, hn⟩
    have hI : t ∈ Icc t₀ b := Ioo_subset_Icc_self ht
    have hP : t ∈ (P none).times := by by_contra hc; exact hn (Or.inl ⟨hI, hc⟩)
    have hA : t ∈ A := by by_contra hc; exact hn (Or.inr ⟨hI, hc⟩)
    exact ⟨⟨hSpast ⟨hP, hI⟩, hA, hI⟩, ht⟩
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub))
  rw [measure_sdiff_null (measure_union_null
    (measure_mono_null (sdiff_subset_sdiff_left hab) (P none).null_compl) (h t₀ b hab).1),
    Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht₀b)

/-- **The time `t₀` is eventually a source time.** If the pairs converge on compact windows,
uniformly over `J ∋ t₀`, and conjugate heat flows on downward-closed truncations converge within
the correspondence restricted to a window `[t₀, b]`, `t₀ < b`, whose actual limit times lie in the
limit truncation, then eventually `t₀` lies in the source truncation and is embedded for the
source and the limit flow. -/
theorem ConvergesWithinOnWindows.eventually_mem_of_conjugateFlowConvergesWithin_window
    (h : ConvergesWithinOnWindows P C J) {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {t₀ b : ℝ} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithin (C.restrictTime (inter_subset_left : A ∩ Icc t₀ b ⊆ A))
      S hS μ J₀)
    (ht₀J : t₀ ∈ J) (ht₀b : t₀ < b) (hab : Icc t₀ b ⊆ I none)
    (hSpast : (P none).times ∩ Icc t₀ b ⊆ S none) :
    ∀ᶠ n in atTop, t₀ ∈ S (some n) ∧ t₀ ∈ C.commonTimes (some n) none := by
  have hpos := h.volume_window_ne_zero ht₀b hab hSpast
  obtain ⟨-, -, E, -, hgood, hvol, -⟩ := hμ
  filter_upwards [hgood, hvol.eventually_lt_const (pos_iff_ne_zero.mpr hpos), (h t₀ b hab).2.1]
    with n hn hvn hJn
  obtain ⟨s, hsG, hsE⟩ := not_subset.mp fun hsub => (measure_mono hsub).not_gt hvn
  have hs' : s ∈ (S (some n) ∩ (A ∩ Icc t₀ b)) \ E n := by
    rw [hn.2.1]
    exact ⟨hsG.1, hsE⟩
  have hc := hJn ⟨ht₀J, left_mem_Icc.mpr ht₀b.le⟩
  exact ⟨hdown _ t₀ (C.subset_domain _ hc.1) s hs'.1.1 hsG.2.1.le, hc⟩

/-- **The common step of journal Theorem 6.15(b) on windows.** Let the pairs converge on compact
windows, with time-wise subsequences, and conjugate heat flows on truncations converge within the
correspondence restricted to a window `[t₀, b]` of the limit interval whose actual limit times lie
in the limit truncation. Along any subsequence `ns` and below any `c ∈ (t₀, b]`, there are a
further subsequence `ns ∘ ψ` and a time `T ∈ (t₀, c)` of every truncation along it, embedded for
every flow of the correspondence restricted to `[t₀, T]` and reindexed by `ns ∘ ψ`, at which the
conjugate heat flows converge strictly within that correspondence, while the pairs converge in it
uniformly over `(J ∪ {T}) ∩ [t₀, T]`. -/
theorem ConvergesWithinOnWindows.exists_timewise_window (h : ConvergesWithinOnWindows P C J)
    (htw : HasTimewiseSubsequences P C J) {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {t₀ b : ℝ} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithin (C.restrictTime (inter_subset_left : A ∩ Icc t₀ b ⊆ A))
      S hS μ J₀)
    (hab : Icc t₀ b ⊆ I none) (hSpast : (P none).times ∩ Icc t₀ b ⊆ S none)
    {ns : ℕ → ℕ} (hns : StrictMono ns) {c : ℝ} (ht₀c : t₀ < c) (hcb : c ≤ b) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ T : ℝ, T ∈ Ioo t₀ c ∧
      ∃ hT : ∀ o, T ∈ ((C.restrictTime (inter_subset_left : A ∩ Icc t₀ T ⊆ A)).reindex
        (Option.map (ns ∘ ψ))).times o,
      ∃ hTS : ∀ o : Option ℕ, T ∈ S (o.map (ns ∘ ψ)),
        ((C.restrictTime (inter_subset_left : A ∩ Icc t₀ T ⊆ A)).reindex
          (Option.map (ns ∘ ψ))).StrictlyConvergesWithin hT
            (fun o => (μ (o.map (ns ∘ ψ))).probability ⟨T, hTS o⟩) ∧
        Tendsto (fun k => ((C.restrictTime (inter_subset_left : A ∩ Icc t₀ T ⊆ A)).reindex
          (Option.map (ns ∘ ψ))).fDistanceWithin (some k) none
            (P ((some k).map (ns ∘ ψ))).conjugate (P none).conjugate ((J ∪ {T}) ∩ Icc t₀ T))
          atTop (𝓝 0) := by
  classical
  -- Theorem 6.15(a) along `ns`, then Lemma 6.3 along the further subsequence
  obtain ⟨κ₁, hκ₁, N₁, hN₁, htw₁⟩ := hμ.exists_subsequence_ae_strict hns
  obtain ⟨κ₂, hκ₂, Z, hZ, htw₂⟩ := htw (ns ∘ κ₁) (hns.comp hκ₁)
  have hnull : volume ((Icc t₀ b \ (P none).times) ∪ (Icc t₀ b \ A) ∪ N₁ ∪ Z) = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (measure_mono_null (sdiff_subset_sdiff_left hab) (P none).null_compl) (h t₀ b hab).1)
      hN₁) hZ
  obtain ⟨T, hTc, hTZ⟩ := exists_mem_Ioo_notMem_of_null ht₀c hnull
  have hTb : T ∈ Icc t₀ b := ⟨hTc.1.le, hTc.2.le.trans hcb⟩
  have hTI : T ∈ I none := hab hTb
  have hTP : T ∈ (P none).times := by
    by_contra hn
    exact hTZ (Or.inl (Or.inl (Or.inl ⟨hTb, hn⟩)))
  have hTA : T ∈ A := by
    by_contra hn
    exact hTZ (Or.inl (Or.inl (Or.inr ⟨hTb, hn⟩)))
  have hTS : T ∈ S none := hSpast ⟨hTP, hTb⟩
  obtain ⟨hev₁, hW₁⟩ := htw₁ T ⟨⟨hTS, hTA, hTb⟩, fun hn => hTZ (Or.inl (Or.inr hn))⟩
  have hwin : Icc t₀ T ⊆ I none := (Icc_subset_Icc_right (hTc.2.le.trans hcb)).trans hab
  obtain ⟨-, hconv₁, hconv₂⟩ := htw₂ T ⟨hTI, fun hn => hTZ (Or.inr hn)⟩ t₀ T hwin
  -- a shift putting `T` in every truncation and every embedding domain
  have hκ₂t := hκ₂.tendsto_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hκ₂t.eventually hev₁).and hconv₁)
  have hsh : StrictMono fun k : ℕ => k + N₀ := fun a b hab => Nat.add_lt_add_right hab N₀
  have hTmem : T ∈ (J ∪ {T}) ∩ Icc t₀ T := ⟨Or.inr rfl, hTc.1.le, le_rfl⟩
  have hTW : T ∈ A ∩ Icc t₀ T := ⟨hTA, hTc.1.le, le_rfl⟩
  refine ⟨fun k => κ₁ (κ₂ (k + N₀)), hκ₁.comp (hκ₂.comp hsh), T, hTc, ?_⟩
  have hT : ∀ o, T ∈ ((C.restrictTime (inter_subset_left : A ∩ Icc t₀ T ⊆ A)).reindex
      (Option.map (ns ∘ fun k => κ₁ (κ₂ (k + N₀))))).times o := by
    rintro (_ | k)
    · exact ⟨((hN₀ N₀ le_rfl).2 hTmem).2, hTW⟩
    · exact ⟨((hN₀ (k + N₀) le_add_self).2 hTmem).1, hTW⟩
  have hTS' : ∀ o : Option ℕ, T ∈ S (o.map (ns ∘ fun k => κ₁ (κ₂ (k + N₀)))) := by
    rintro (_ | k)
    · exact hTS
    · exact (hN₀ (k + N₀) le_add_self).1.1
  refine ⟨hT, hTS', ?_, ?_⟩
  · change Tendsto _ atTop (𝓝 0)
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    have hshift : Tendsto (fun k => κ₂ (k + N₀)) atTop atTop :=
      hκ₂t.comp (tendsto_add_atTop_nat N₀)
    filter_upwards [hshift.eventually (hW₁ δ hδ)] with k hk
    exact hk (hTS' (some k)) hTS ⟨⟨(hT (some k)).1, hTA, hTb⟩, ⟨(hT none).1, hTA, hTb⟩⟩
  · refine (hconv₂.comp (tendsto_add_atTop_nat N₀)).congr fun k => ?_
    simp only [Function.comp_apply]
    rw [fDistanceWithin_restrictTime_reindex, fDistanceWithin_restrictTime_reindex,
      fDistanceWithin_reindex]
    rfl

/-- **Journal Theorem 6.15(b), weak convergence, on windows**, qualified by a later window time:
let the pairs converge on compact windows, uniformly over a set `J ∋ t₀`, with time-wise
subsequences, and let conjugate heat flows on downward-closed truncations converge within the
correspondence restricted to a window `[t₀, b]`, `t₀ < b`, of the limit interval whose actual
limit times lie in the limit truncation. Then the embedded probabilities at `t₀` converge weakly:
every `[0,1]`-valued Lipschitz test has converging integrals. No moment assumption is made. -/
theorem ConvergesWithinOnWindows.tendsto_integral_of_conjugateFlowConvergesWithin_window
    (h : ConvergesWithinOnWindows P C J) (htw : HasTimewiseSubsequences P C J)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {t₀ b : ℝ} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithin (C.restrictTime (inter_subset_left : A ∩ Icc t₀ b ⊆ A))
      S hS μ J₀)
    (ht₀J : t₀ ∈ J) (ht₀S : t₀ ∈ S none) (ht₀b : t₀ < b) (hab : Icc t₀ b ⊆ I none)
    (hSpast : (P none).times ∩ Icc t₀ b ⊆ S none)
    (hA : t₀ ∈ A) (f : C.Space ⟨t₀, hA⟩ →ᵇ ℝ) {K : ℝ≥0} (hfL : LipschitzWith K f)
    (hf01 : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    (∀ᶠ n in atTop, t₀ ∈ S (some n) ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t₀ ∈ S (some n))
        (hc : t₀ ∈ C.commonTimes (some n) none),
          |∫ x, f (C.embedding (some n) ⟨t₀, hc.1⟩ x)
              ∂((μ (some n)).probability ⟨t₀, hn⟩).toMeasure -
            ∫ x, f (C.embedding none ⟨t₀, hc.2⟩ x)
              ∂((μ none).probability ⟨t₀, ht₀S⟩).toMeasure| ≤ ε := by
  classical
  refine ⟨h.eventually_mem_of_conjugateFlowConvergesWithin_window hS hdown hμ ht₀J ht₀b hab
    hSpast, fun ε hε => ?_⟩
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop hcon
  set α : ℝ := min ε 1 / 4 with hα_def
  have hα : 0 < α := by positivity
  have hα1 : α ≤ 1 / 4 := by
    rw [hα_def]
    linarith [min_le_right ε 1]
  have hαε : 3 * α < ε := by
    rw [hα_def]
    linarith [min_le_left ε 1]
  -- a later time `T`, a subsequence, strict convergence at `T` and the window convergence
  obtain ⟨ψ, -, T, hTc, hT'', hTS', hstrict, hlim'⟩ :=
    h.exists_timewise_window htw hS hμ hab hSpast hns ht₀b le_rfl
  have hTS : T ∈ S none := hTS' none
  let g' : ℕ → ℕ := ns ∘ ψ
  let C' := (C.restrictTime (inter_subset_left : A ∩ Icc t₀ T ⊆ A)).reindex (Option.map g')
  -- the normalized restriction of the limit probability at `T` to a large ball
  let m : Measure (((P none).flow.restrict (hS none)).Slice ⟨T, hTS⟩) :=
    ((μ none).probability ⟨T, hTS⟩).toMeasure
  obtain ⟨x₀⟩ := ((μ none).probability ⟨T, hTS⟩).nonempty
  have hball : Tendsto (fun N : ℕ => m (closedBall x₀ N)) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := m)
      (fun a b hab => closedBall_subset_closedBall (Nat.cast_le.mpr hab) : Monotone
        (fun N : ℕ => closedBall x₀ (N : ℝ)))
    rwa [iUnion_closedBall_nat, measure_univ] at this
  have h1α : ENNReal.ofReal (1 - α) < 1 :=
    (ENNReal.ofReal_lt_one).mpr (by linarith)
  obtain ⟨R, hR⟩ := (hball.eventually (lt_mem_nhds h1α)).exists
  set B := closedBall x₀ (R : ℝ) with hB_def
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  set a : ℝ := (m B).toReal with ha_def
  have hmB : m B = ENNReal.ofReal a := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have ha1 : a ≤ 1 := by
    rw [ha_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((prob_le_one).trans_eq ENNReal.ofReal_one.symm)
  have haα : 1 - α < a := by
    have := hR
    rw [hmB] at this
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp this
  have ha0 : 0 < a := by linarith
  have hmB0 : m B ≠ 0 := by
    rw [hmB]
    exact (ENNReal.ofReal_pos.mpr ha0).ne'
  have hcondP : IsProbabilityMeasure m[|B] := cond_isProbabilityMeasure hmB0
  let νL : ProbabilityMeasure (((P none).flow.restrict (hS none)).Slice ⟨T, hTS⟩) :=
    ⟨m[|B], hcondP⟩
  have hc : (ENNReal.ofReal a)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha0).ne'
  have hleν : νL.toMeasure ≤ (ENNReal.ofReal a)⁻¹ • m := by
    refine Measure.le_iff.mpr fun s hs => ?_
    change (m B)⁻¹ * m.restrict B s ≤ (ENNReal.ofReal a)⁻¹ * m s
    rw [hmB]
    exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
  have hmomν : wassersteinOnePrimal νL (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ := by
    rw [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac]
    change ∫⁻ y, edist x₀ y ∂(m[|B]) ≠ ∞
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (R : ℝ)))
      ((lintegral_mono_ae (g := fun _ => ENNReal.ofReal R)
        ((ae_cond_mem hBm).mono fun y hy => ?_)).trans_eq ?_)
    · rw [edist_dist, dist_comm]
      exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hy)
    · rw [lintegral_const, measure_univ, mul_one]
  -- reweighted optimal couplings at `T`
  have hcpl (k : ℕ) := exists_isCoupling_lintegral_edist_eq_of_isometry
    ((μ (some (g' k))).probability ⟨T, hTS' (some k)⟩) ((μ none).probability ⟨T, hTS⟩)
    (C.isometry_embedding (some (g' k)) ⟨T, (hT'' (some k)).1⟩)
    (C.isometry_embedding none ⟨T, (hT'' none).1⟩)
  choose q hq hqc using hcpl
  have hrw (k : ℕ) := (hq k).exists_reweight_snd hleν
  choose q' hq'p hq's hq'c using hrw
  let ν' (k : ℕ) : ProbabilityMeasure
      (((P (some (g' k))).flow.restrict (hS (some (g' k)))).Slice ⟨T, hTS' (some k)⟩) :=
    ⟨(q' k).fst, ⟨by rw [Measure.fst_univ]; exact (hq'p k).measure_univ⟩⟩
  have hν'dom (k : ℕ) : (ν' k).toMeasure ≤ (ENNReal.ofReal a)⁻¹ •
      ((μ (some (g' k))).probability ⟨T, hTS' (some k)⟩).toMeasure := by
    refine Measure.le_iff.mpr fun s hs => ?_
    have h1 := hq'c k ((Prod.fst ⁻¹' s).indicator 1)
      ((measurable_one.indicator (measurable_fst hs)))
    rw [lintegral_indicator_one (measurable_fst hs), lintegral_indicator_one
      (measurable_fst hs)] at h1
    change (q' k).fst s ≤ _
    rw [Measure.fst_apply hs, Measure.smul_apply, smul_eq_mul]
    refine h1.trans_eq ?_
    rw [← Measure.fst_apply hs, (hq k).fst_eq]
  let μ' : ∀ o : Option ℕ,
      ProbabilityMeasure ((P (o.map g')).flow.Slice ⟨T, C'.subset_domain o (hT'' o)⟩) :=
    fun o => match o with
      | none => νL
      | some k => ν' k
  have hμ' : C'.StrictlyConvergesWithin hT'' μ' := by
    have hW : Tendsto (fun k => wassersteinOnePrimal
        (((μ (some (g' k))).probability ⟨T, hTS' (some k)⟩).map
          (C.embedding (some (g' k)) ⟨T, (hT'' (some k)).1⟩))
        (((μ none).probability ⟨T, hTS⟩).map (C.embedding none ⟨T, (hT'' none).1⟩)))
        atTop (𝓝 0) := hstrict
    have hW' := ENNReal.Tendsto.const_mul hW (Or.inr hc)
    rw [mul_zero] at hW'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW'
      (fun _ => zero_le) fun k => ?_
    have hik : Isometry fun x : ((P (some (g' k))).flow.restrict (hS (some (g' k)))).Slice
        ⟨T, hTS' (some k)⟩ => C.embedding (some (g' k)) ⟨T, (hT'' (some k)).1⟩ x :=
      C.isometry_embedding (some (g' k)) ⟨T, (hT'' (some k)).1⟩
    have hin : Isometry fun x : ((P none).flow.restrict (hS none)).Slice ⟨T, hTS⟩ =>
        C.embedding none ⟨T, (hT'' none).1⟩ x :=
      C.isometry_embedding none ⟨T, (hT'' none).1⟩
    refine (wassersteinOnePrimal_map_le_coupling_cost (ν' k) νL (q := q' k) ⟨rfl, hq's k⟩
      hik hin).trans ?_
    refine (hq'c k _ ?_).trans_eq (by rw [hqc k])
    exact ((hik.continuous.comp continuous_fst).edist
      (hin.continuous.comp continuous_snd)).measurable
  have h613 := C'.conjugateFlowConvergesWithin_terminalFlow
    (fun o : Option ℕ => (P (o.map g')).conjugate) hT'' (J := (J ∪ {T}) ∩ Icc t₀ T)
    ⟨Or.inr rfl, hTc.1.le, le_rfl⟩ ((P none).fullSupport _) hlim' μ' hμ' (x₀ := x₀) hmomν
  obtain ⟨-, hW₀⟩ := h613.eventually_wassersteinOnePrimal_le
    (⟨⟨Or.inl ht₀J, le_rfl, hTc.1.le⟩, mem_Iic.mpr hTc.1.le⟩ :
      t₀ ∈ ((J ∪ {T}) ∩ Icc t₀ T) ∩ Iic T)
  set δ : ℝ := α / (K + 1) with hδ_def
  have hδ : 0 < δ := by positivity
  have hKδ : (K : ℝ) * δ ≤ α := by
    rw [hδ_def, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨k, hk⟩ := (hW₀ (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)).exists
  refine hbad (ψ k) fun hn hcn => ?_
  -- the generated flows at `t₀` and their domination
  have hW0 : t₀ ∈ A ∩ Icc t₀ T := ⟨hA, le_rfl, hTc.1.le⟩
  have ht₀k : t₀ ∈ (P (some (g' k))).times ∩ Iic T :=
    ⟨C.subset_domain _ hcn.1, mem_Iic.mpr hTc.1.le⟩
  have ht₀n : t₀ ∈ (P none).times ∩ Iic T := ⟨C.subset_domain _ hcn.2, mem_Iic.mpr hTc.1.le⟩
  have hTk : T ∈ (P (some (g' k))).times ∩ Iic T :=
    ⟨C'.subset_domain (some k) (hT'' (some k)), mem_Iic.mpr le_rfl⟩
  have hTn : T ∈ (P none).times ∩ Iic T :=
    ⟨C'.subset_domain none (hT'' none), mem_Iic.mpr le_rfl⟩
  have e₁ : (C'.terminalFlow hT'' μ' (some k)).probability ⟨T, hTk⟩ = ν' k :=
    conjugateFlowFrom_probability_terminal _ _ _ _ _ hTk
  have e₂ : (C'.terminalFlow hT'' μ' none).probability ⟨T, hTn⟩ = νL :=
    conjugateFlowFrom_probability_terminal _ _ _ _ _ hTn
  let muTk := conjugateFlowFrom (P (some (g' k))).flow ⟨T, hS _ (hTS' (some k))⟩
    ((μ (some (g' k))).probability ⟨T, hTS' (some k)⟩)
    (inter_subset_left : (P (some (g' k))).times ∩ Iic T ⊆ _) fun _ hs => hs.2
  let muTn := conjugateFlowFrom (P none).flow ⟨T, hS _ hTS⟩ ((μ none).probability ⟨T, hTS⟩)
    (inter_subset_left : (P none).times ∩ Iic T ⊆ _) fun _ hs => hs.2
  have e₃ : muTk.probability ⟨T, hTk⟩ = (μ (some (g' k))).probability ⟨T, hTS' (some k)⟩ :=
    conjugateFlowFrom_probability_terminal _ _ _ _ _ hTk
  have e₄ : muTn.probability ⟨T, hTn⟩ = (μ none).probability ⟨T, hTS⟩ :=
    conjugateFlowFrom_probability_terminal _ _ _ _ _ hTn
  have hdomk : ((C'.terminalFlow hT'' μ' (some k)).probability ⟨t₀, ht₀k⟩).toMeasure ≤
      (ENNReal.ofReal a)⁻¹ • ((μ (some (g' k))).probability ⟨t₀, hn⟩).toMeasure := by
    have h₀ := ConjugateHeatFlow.le_smul_of_le _ (C'.terminalFlow hT'' μ' (some k)) muTk
      ⟨t₀, ht₀k⟩ ⟨T, hTk⟩ hTc.1.le (A := (ENNReal.ofReal a)⁻¹) (by
        rw [e₁, e₃]
        exact hν'dom k)
    have e₅ : muTk.probability ⟨t₀, ht₀k⟩ = (μ (some (g' k))).probability ⟨t₀, hn⟩ :=
      conjugateFlowFrom_probability_eq _ _ _ (hTS' (some k)) _ _ hn ht₀k
    rwa [e₅] at h₀
  have hdomn : ((C'.terminalFlow hT'' μ' none).probability ⟨t₀, ht₀n⟩).toMeasure ≤
      (ENNReal.ofReal a)⁻¹ • ((μ none).probability ⟨t₀, ht₀S⟩).toMeasure := by
    have h₀ := ConjugateHeatFlow.le_smul_of_le _ (C'.terminalFlow hT'' μ' none) muTn
      ⟨t₀, ht₀n⟩ ⟨T, hTn⟩ hTc.1.le (A := (ENNReal.ofReal a)⁻¹) (by
        rw [e₂, e₄]
        exact hleν)
    have e₅ : muTn.probability ⟨t₀, ht₀n⟩ = (μ none).probability ⟨t₀, ht₀S⟩ :=
      conjugateFlowFrom_probability_eq _ _ _ hTS _ _ ht₀S ht₀n
    rwa [e₅] at h₀
  -- the squeeze
  have hfm (o : Option ℕ) (ho : t₀ ∈ C.times o) :
      Measurable fun x => f (C.embedding o ⟨t₀, ho⟩ x) :=
    (f.continuous.comp (C.isometry_embedding o _).continuous).measurable
  have hsqk := abs_integral_sub_mul_integral_le_of_le_smul
    ((μ (some (g' k))).probability ⟨t₀, hn⟩)
    ((C'.terminalFlow hT'' μ' (some k)).probability ⟨t₀, ht₀k⟩) ha0 ha1 hdomk
    (hfm _ hcn.1) fun x => hf01 _
  have hsqn := abs_integral_sub_mul_integral_le_of_le_smul ((μ none).probability ⟨t₀, ht₀S⟩)
    ((C'.terminalFlow hT'' μ' none).probability ⟨t₀, ht₀n⟩) ha0 ha1 hdomn (hfm _ hcn.2)
    fun x => hf01 _
  have hWk := hk ht₀k ht₀n ⟨⟨hcn.1, hW0⟩, ⟨hcn.2, hW0⟩⟩
  have hφk : Measurable fun x : ((P (some (g' k))).flow.restrict
      (inter_subset_left : (P (some (g' k))).times ∩ Iic T ⊆ _)).Slice ⟨t₀, ht₀k⟩ =>
      C.embedding (some (g' k)) ⟨t₀, hcn.1⟩ x :=
    (C.isometry_embedding (some (g' k)) ⟨t₀, hcn.1⟩).continuous.measurable
  have hφn : Measurable fun x : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iic T ⊆ _)).Slice ⟨t₀, ht₀n⟩ =>
      C.embedding none ⟨t₀, hcn.2⟩ x :=
    (C.isometry_embedding none ⟨t₀, hcn.2⟩).continuous.measurable
  have hG := (abs_integral_comp_sub_le_mul_wassersteinOnePrimal
    ((C'.terminalFlow hT'' μ' (some k)).probability ⟨t₀, ht₀k⟩)
    ((C'.terminalFlow hT'' μ' none).probability ⟨t₀, ht₀n⟩) hφk hφn f hfL).trans
    (mul_le_mul' le_rfl hWk)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hG
  set Fk := ∫ x, f (C.embedding (some (g' k)) ⟨t₀, hcn.1⟩ x)
    ∂((μ (some (g' k))).probability ⟨t₀, hn⟩).toMeasure
  set Fn := ∫ x, f (C.embedding none ⟨t₀, hcn.2⟩ x) ∂((μ none).probability ⟨t₀, ht₀S⟩).toMeasure
  set Gk := ∫ x, f (C.embedding (some (g' k)) ⟨t₀, hcn.1⟩ x)
    ∂((C'.terminalFlow hT'' μ' (some k)).probability ⟨t₀, ht₀k⟩).toMeasure
  set Gn := ∫ x, f (C.embedding none ⟨t₀, hcn.2⟩ x)
    ∂((C'.terminalFlow hT'' μ' none).probability ⟨t₀, ht₀n⟩).toMeasure
  have hGb : |Gk - Gn| ≤ α := hG.trans hKδ
  have haG : |a * Gk - a * Gn| ≤ α := by
    rw [← mul_sub, abs_mul, abs_of_pos ha0]
    nlinarith [abs_nonneg (Gk - Gn)]
  have hk' : |Fk - a * Gk| ≤ 1 - a := hsqk
  have hn' : |Fn - a * Gn| ≤ 1 - a := hsqn
  change |Fk - Fn| ≤ ε
  rw [abs_le] at hk' hn' haG ⊢
  constructor <;> linarith [hk'.1, hk'.2, hn'.1, hn'.2, haG.1, haG.2]

/-- **Journal Theorem 6.15(b), finite first moments, at one time, on windows**: under the
hypotheses of `ConvergesWithinOnWindows.tendsto_integral_of_conjugateFlowConvergesWithin_window`,
if the limit conjugate heat flow has finite first moment at the times of `(t₀, b)`, the embedded
probabilities at `t₀` converge in the primal `W₁` distance of the ambient slice. -/
theorem ConvergesWithinOnWindows.eventually_wassersteinOnePrimal_le_of_window
    (h : ConvergesWithinOnWindows P C J) (htw : HasTimewiseSubsequences P C J)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {t₀ b : ℝ} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithin (C.restrictTime (inter_subset_left : A ∩ Icc t₀ b ⊆ A))
      S hS μ J₀)
    (ht₀J : t₀ ∈ J) (ht₀S : t₀ ∈ S none) (ht₀b : t₀ < b) (hab : Icc t₀ b ⊆ I none)
    (hSpast : (P none).times ∩ Icc t₀ b ⊆ S none)
    (hmom : ∀ t (ht : t ∈ S none), t₀ < t → t < b →
      ∃ x₀ : ((P none).flow.restrict (hS none)).Slice ⟨t, ht⟩,
        wassersteinOnePrimal ((μ none).probability ⟨t, ht⟩)
          (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    (∀ᶠ n in atTop, t₀ ∈ S (some n) ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t₀ ∈ S (some n))
        (hc : t₀ ∈ C.commonTimes (some n) none),
          wassersteinOnePrimal
            (((μ (some n)).probability ⟨t₀, hn⟩).map (C.embedding (some n) ⟨t₀, hc.1⟩))
            (((μ none).probability ⟨t₀, ht₀S⟩).map (C.embedding none ⟨t₀, hc.2⟩)) ≤ ε := by
  classical
  refine ⟨h.eventually_mem_of_conjugateFlowConvergesWithin_window hS hdown hμ ht₀J ht₀b hab
    hSpast, fun ε hε => ?_⟩
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop hcon
  obtain ⟨ψ, -, T, hTc, hT, hTS', hstrict, hlim⟩ :=
    h.exists_timewise_window htw hS hμ hab hSpast hns ht₀b le_rfl
  let g : ℕ → ℕ := ns ∘ ψ
  let C' := (C.restrictTime (inter_subset_left : A ∩ Icc t₀ T ⊆ A)).reindex (Option.map g)
  let μ' : ∀ o : Option ℕ,
      ProbabilityMeasure ((P (o.map g)).flow.Slice ⟨T, C'.subset_domain o (hT o)⟩) :=
    fun o => (μ (o.map g)).probability ⟨T, hTS' o⟩
  have hμ' : C'.StrictlyConvergesWithin hT μ' := hstrict
  obtain ⟨x₀, hx₀⟩ := hmom T (hTS' none) hTc.1 (hTc.2.trans_le le_rfl)
  have h613 := C'.conjugateFlowConvergesWithin_terminalFlow
    (fun o : Option ℕ => (P (o.map g)).conjugate) hT (J := (J ∪ {T}) ∩ Icc t₀ T)
    ⟨Or.inr rfl, hTc.1.le, le_rfl⟩ ((P none).fullSupport _) hlim μ' hμ' (x₀ := x₀) hx₀
  obtain ⟨-, hW₀⟩ := h613.eventually_wassersteinOnePrimal_le
    (⟨⟨Or.inl ht₀J, le_rfl, hTc.1.le⟩, mem_Iic.mpr hTc.1.le⟩ :
      t₀ ∈ ((J ∪ {T}) ∩ Icc t₀ T) ∩ Iic T)
  obtain ⟨k, hk⟩ := (hW₀ ε hε).exists
  refine hbad (ψ k) fun hn hcn => ?_
  have hW0 : t₀ ∈ A ∩ Icc t₀ T := ⟨C.subset_ambient none hcn.2, le_rfl, hTc.1.le⟩
  have ht₀k : t₀ ∈ (P (some (g k))).times ∩ Iic T :=
    ⟨C.subset_domain _ hcn.1, mem_Iic.mpr hTc.1.le⟩
  have ht₀n : t₀ ∈ (P none).times ∩ Iic T := ⟨C.subset_domain _ hcn.2, mem_Iic.mpr hTc.1.le⟩
  have e₁ : (C'.terminalFlow hT μ' (some k)).probability ⟨t₀, ht₀k⟩ =
      (μ (some (g k))).probability ⟨t₀, hn⟩ :=
    conjugateFlowFrom_probability_eq _ _ _ (hTS' (some k)) _ _ hn ht₀k
  have e₂ : (C'.terminalFlow hT μ' none).probability ⟨t₀, ht₀n⟩ =
      (μ none).probability ⟨t₀, ht₀S⟩ :=
    conjugateFlowFrom_probability_eq _ _ _ (hTS' none) _ _ ht₀S ht₀n
  have h₁ := hk ht₀k ht₀n ⟨⟨hcn.1, hW0⟩, ⟨hcn.2, hW0⟩⟩
  rw [e₁, e₂] at h₁
  exact h₁

/-- **Journal Theorem 6.15(b), weak convergence, on compact time-intervals**: let the pairs over
an interval limit domain converge within the correspondence on compact time-intervals, uniformly
over `J ∋ t₀`, and conjugate heat flows on downward-closed truncations converge on the compact
intervals of a hull containing a window `[t₀, b]`, `t₀ < b`, of the limit interval whose actual
limit times lie in the limit truncation. Then the embedded probabilities at `t₀` converge
weakly. -/
theorem ConvergesWithinOnCompacts.tendsto_integral_of_conjugateFlowConvergesWithinOnCompactsIn
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ K : Set ℝ}
    (hμ : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J₀ K)
    {t₀ b : ℝ} (ht₀J : t₀ ∈ J) (ht₀S : t₀ ∈ S none) (ht₀b : t₀ < b) (hK : Icc t₀ b ⊆ K)
    (hab : Icc t₀ b ⊆ I none) (hSpast : (P none).times ∩ Icc t₀ b ⊆ S none)
    (hA : t₀ ∈ A) (f : C.Space ⟨t₀, hA⟩ →ᵇ ℝ) {L : ℝ≥0} (hfL : LipschitzWith L f)
    (hf01 : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    (∀ᶠ n in atTop, t₀ ∈ S (some n) ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t₀ ∈ S (some n))
        (hc : t₀ ∈ C.commonTimes (some n) none),
          |∫ x, f (C.embedding (some n) ⟨t₀, hc.1⟩ x)
              ∂((μ (some n)).probability ⟨t₀, hn⟩).toMeasure -
            ∫ x, f (C.embedding none ⟨t₀, hc.2⟩ x)
              ∂((μ none).probability ⟨t₀, ht₀S⟩).toMeasure| ≤ ε :=
  h.convergesWithinOnWindows.tendsto_integral_of_conjugateFlowConvergesWithin_window
    (h.hasTimewiseSubsequences hI) hS hdown (hμ t₀ b hK) ht₀J ht₀S ht₀b hab hSpast hA f hfL hf01

/-- **Journal Theorem 6.15(b), finite first moments, at one time, on compact time-intervals**:
under the hypotheses of
`ConvergesWithinOnCompacts.tendsto_integral_of_conjugateFlowConvergesWithinOnCompactsIn`, if the
limit conjugate heat flow has finite first moment at the times of `(t₀, b)`, the embedded
probabilities at `t₀` converge in the primal `W₁` distance. -/
theorem ConvergesWithinOnCompacts.eventually_wassersteinOnePrimal_le_of_onCompactsIn
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ K : Set ℝ}
    (hμ : ConjugateFlowConvergesWithinOnCompactsIn C S hS μ J₀ K)
    {t₀ b : ℝ} (ht₀J : t₀ ∈ J) (ht₀S : t₀ ∈ S none) (ht₀b : t₀ < b) (hK : Icc t₀ b ⊆ K)
    (hab : Icc t₀ b ⊆ I none) (hSpast : (P none).times ∩ Icc t₀ b ⊆ S none)
    (hmom : ∀ t (ht : t ∈ S none), t₀ < t → t < b →
      ∃ x₀ : ((P none).flow.restrict (hS none)).Slice ⟨t, ht⟩,
        wassersteinOnePrimal ((μ none).probability ⟨t, ht⟩)
          (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    (∀ᶠ n in atTop, t₀ ∈ S (some n) ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t₀ ∈ S (some n))
        (hc : t₀ ∈ C.commonTimes (some n) none),
          wassersteinOnePrimal
            (((μ (some n)).probability ⟨t₀, hn⟩).map (C.embedding (some n) ⟨t₀, hc.1⟩))
            (((μ none).probability ⟨t₀, ht₀S⟩).map (C.embedding none ⟨t₀, hc.2⟩)) ≤ ε :=
  h.convergesWithinOnWindows.eventually_wassersteinOnePrimal_le_of_window
    (h.hasTimewiseSubsequences hI) hS hdown (hμ t₀ b hK) ht₀J ht₀S ht₀b hab hSpast hmom

/-- **Journal Theorem 6.15(b), weak convergence, literal compact clause**: the conjugate heat
flows converge on the compact intervals of the limit truncation (journal Definition 6.7 on
compact time-intervals) and a window `[t₀, b]`, `t₀ < b`, lies in the limit truncation. -/
theorem ConvergesWithinOnCompacts.tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithinOnCompacts C S hS μ J₀)
    {t₀ b : ℝ} (ht₀J : t₀ ∈ J) (ht₀S : t₀ ∈ S none) (ht₀b : t₀ < b) (hb : Icc t₀ b ⊆ S none)
    (hA : t₀ ∈ A) (f : C.Space ⟨t₀, hA⟩ →ᵇ ℝ) {L : ℝ≥0} (hfL : LipschitzWith L f)
    (hf01 : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    (∀ᶠ n in atTop, t₀ ∈ S (some n) ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t₀ ∈ S (some n))
        (hc : t₀ ∈ C.commonTimes (some n) none),
          |∫ x, f (C.embedding (some n) ⟨t₀, hc.1⟩ x)
              ∂((μ (some n)).probability ⟨t₀, hn⟩).toMeasure -
            ∫ x, f (C.embedding none ⟨t₀, hc.2⟩ x)
              ∂((μ none).probability ⟨t₀, ht₀S⟩).toMeasure| ≤ ε :=
  h.tendsto_integral_of_conjugateFlowConvergesWithinOnCompactsIn hI hS hdown
    ((conjugateFlowConvergesWithinOnCompactsIn_self_iff).mpr hμ) ht₀J ht₀S ht₀b hb
    (fun _ ht => (P none).subset (hS none (hb ht))) (fun _ ht => hb ht.2) hA f hfL hf01

/-- **Journal Theorem 6.15(b), finite first moments, at one time, literal compact clause.** -/
theorem ConvergesWithinOnCompacts.eventually_wassersteinOnePrimal_le_of_onCompacts
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithinOnCompacts C S hS μ J₀)
    {t₀ b : ℝ} (ht₀J : t₀ ∈ J) (ht₀S : t₀ ∈ S none) (ht₀b : t₀ < b) (hb : Icc t₀ b ⊆ S none)
    (hmom : ∀ t (ht : t ∈ S none), t₀ < t → t < b →
      ∃ x₀ : ((P none).flow.restrict (hS none)).Slice ⟨t, ht⟩,
        wassersteinOnePrimal ((μ none).probability ⟨t, ht⟩)
          (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    (∀ᶠ n in atTop, t₀ ∈ S (some n) ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t₀ ∈ S (some n))
        (hc : t₀ ∈ C.commonTimes (some n) none),
          wassersteinOnePrimal
            (((μ (some n)).probability ⟨t₀, hn⟩).map (C.embedding (some n) ⟨t₀, hc.1⟩))
            (((μ none).probability ⟨t₀, ht₀S⟩).map (C.embedding none ⟨t₀, hc.2⟩)) ≤ ε :=
  h.eventually_wassersteinOnePrimal_le_of_onCompactsIn hI hS hdown
    ((conjugateFlowConvergesWithinOnCompactsIn_self_iff).mpr hμ) ht₀J ht₀S ht₀b hb
    (fun _ ht => (P none).subset (hS none (hb ht))) (fun _ ht => hb ht.2) hmom
end Bamler.MetricFlowPair
