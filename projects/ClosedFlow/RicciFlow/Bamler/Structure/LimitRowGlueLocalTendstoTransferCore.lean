/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact
import RicciFlow.Bamler.MetricFlow.ConjugateFlowTimewise
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessTools
import RicciFlow.Bamler.Structure.LimitRowRegularScalePointLimitProof

/-! # Point convergence in a window gives point convergence in the whole correspondence

Bamler II (Inventiones 2023), Definition 6.10, Theorem 6.13 and Theorem 6.15(a); the step of the
proof of Theorem 9.21(c) passing from a window to the whole flow.

`pointConvergesWithin_of_restrictIndexedWindow`: let metric flow pairs converge within a
correspondence `C` on compact time-intervals, over an interval limit domain whose limit pair is
fully defined and `H`-concentrated. Let points `Y` of the pairs restricted to a window `(a, c)`
of the limit domain converge within the restricted correspondence, and let points `X` of the
pairs agree with them (the limit, and eventually the sources). Then the `X` converge within `C`.

*Proof.* Let `t∞ ∈ (a, c)` be the limit time and `[a₁, b₁]` a compact interval of its open past.
Pick `a < t₀ < b < t∞` with `[a₁, b₁]` before `t₀`. Inside the window the kernels converge on
`[t₀, b]` (`lrpl_conjugateFlowConvergesWithinOnCompacts_of_restrictIndexed`, then the truncation
congruence `lrgltt_congr`). Along every subsequence: Theorem 6.15(a)
(`exists_subsequence_ae_strict`) and Lemma 6.3 (`exists_subsequence_timewise`) give a further
subsequence and a time `T ∈ (t₀, b)` at which the kernels converge strictly and the pairs converge
uniformly over `{T}`; the window step of Theorem 6.13 (`conjugateFlowConvergesWithin_window`)
gives convergence on `[a₁, b₁]` of the flows generated at `T`, which are the kernels by the
reproduction formula (`conjugateFlowFrom_probability_eq`). The subsequence principle
(`conjugateFlowConvergesWithin_of_forall_subseq`) concludes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure

/-- Convergence of conjugate heat flows with empty retained set only depends on the truncations
inside the ambient set and on the flows there; source agreement is only needed eventually. -/
private theorem lrgltt_congr {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
    {B : Set ℝ} {C : Correspondence.{u, v} F B} {S S' : Option ℕ → Set ℝ}
    {hS : ∀ o, S o ⊆ I o} {hS' : ∀ o, S' o ⊆ I o}
    {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow}
    {μ' : ∀ o, ((F o).restrict (hS' o)).ConjugateHeatFlow} {J J' : Set ℝ}
    (h : C.ConjugateFlowConvergesWithin S hS μ J) (hJ' : J' = ∅)
    (h0 : S' none ∩ B = S none ∩ B)
    (hn : ∀ᶠ n in atTop, S' (some n) ∩ B = S (some n) ∩ B ∧
      ∀ t (ht : t ∈ S (some n)) (ht' : t ∈ S' (some n)),
        (μ' (some n)).probability ⟨t, ht'⟩ = (μ (some n)).probability ⟨t, ht⟩)
    (hp0 : ∀ t (ht : t ∈ S none) (ht' : t ∈ S' none),
      (μ' none).probability ⟨t, ht'⟩ = (μ none).probability ⟨t, ht⟩) :
    C.ConjugateFlowConvergesWithin S' hS' μ' J' := by
  subst hJ'
  obtain ⟨-, -, E, hE, hgood, hvol, hw⟩ := h
  refine ⟨empty_subset _, Eventually.of_forall fun _ => empty_subset _, E, hE, ?_, hvol, ?_⟩
  · filter_upwards [hgood, hn] with n hg hn'
    refine ⟨fun t ht => (notMem_empty t ht.1).elim, ?_, ?_⟩
    · rw [hn'.1, h0]
      exact hg.2.1
    · rw [h0]
      exact hg.2.2
  · intro ε hε
    filter_upwards [hw ε hε, hn] with n hn1 hn' t ht h₀ hc hE'
    have hB : t ∈ B := C.subset_ambient _ hc.1
    have ht1 : t ∈ S (some n) := by
      have h2 : t ∈ S' (some n) ∩ B := ⟨ht, hB⟩
      rw [hn'.1] at h2
      exact h2.1
    have ht0 : t ∈ S none := by
      have h2 : t ∈ S' none ∩ B := ⟨h₀, hB⟩
      rw [h0] at h2
      exact h2.1
    rw [hn'.2 t ht1 ht, hp0 t ht0 h₀]
    exact hn1 t ht1 ht0 hc hE'

/-- The kernels of a restricted flow are the kernels of the flow at the included point. -/
private theorem lrgltt_kernel_restrict {I : Set ℝ} (F : MetricFlow.{u} I) {J : Set ℝ}
    (hJ : J ⊆ I) (y : (F.restrict hJ).SpaceTime) (x : F.SpaceTime)
    (h : (F.restrictSpaceTimeEquiv hJ y).val = x) (s : ℝ) (hs : s ∈ J) (hs' : s ∈ I)
    (h₁ : (⟨s, hs⟩ : J) ≤ y.time) (h₂ : (⟨s, hs'⟩ : I) ≤ x.time) :
    (F.restrict hJ).kernelProbability ⟨s, hs⟩ y.time h₁ y.point =
      F.kernelProbability ⟨s, hs'⟩ x.time h₂ x.point := by
  subst h
  rfl

/-- **Below the window** (Theorems 6.15(a), 6.13 and Lemma 6.3). If the kernels of points
converge within the correspondence restricted to a window `[t₀, b]` before the limit time, they
converge within it restricted to every compact interval of the limit truncation before `t₀`. -/
private theorem lrgltt_below {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (hconv : ConvergesWithinOnCompacts P C ∅) (hI : (I none).OrdConnected)
    {H : ℝ≥0} (hH : (P none).flow.IsHConcentrated H)
    (t : ∀ o, (P o).times) (y : ∀ o, (P o).flow.Slice (t o))
    {t₀ b : ℝ} (ht₀b : t₀ < b) (hbt : b < t none) (hwin : Icc t₀ b ⊆ I none) {J₀ : Set ℝ}
    (hμ : (C.restrictTime (inter_subset_left : A ∩ Icc t₀ b ⊆ A)).ConjugateFlowConvergesWithin
      (fun o => (P o).times ∩ Iio (t o : ℝ)) (fun _ => inter_subset_left)
      (fun o => kernelFlowFrom (P o).flow (t o) (y o) inter_subset_left fun _ hs => hs.2.le)
      J₀)
    {a₁ b₁ : ℝ} (hb₁ : Icc a₁ b₁ ⊆ Iic t₀)
    (hab : Icc a₁ b₁ ⊆ (P none).times ∩ Iio (t none : ℝ)) :
    (C.restrictTime (inter_subset_left : A ∩ Icc a₁ b₁ ⊆ A)).ConjugateFlowConvergesWithin
      (fun o => (P o).times ∩ Iio (t o : ℝ)) (fun _ => inter_subset_left)
      (fun o => kernelFlowFrom (P o).flow (t o) (y o) inter_subset_left fun _ hs => hs.2.le)
      (∅ ∩ Icc a₁ b₁) := by
  classical
  refine SmoothConvergence.conjugateFlowConvergesWithin_of_forall_subseq fun σ hσ => ?_
  -- Theorem 6.15(a) and Lemma 6.3 along `σ`
  obtain ⟨κ₁, hκ₁, N₁, hN₁, htw₁⟩ := hμ.exists_subsequence_ae_strict hσ
  obtain ⟨κ₂, hκ₂, E, -, -, -, hEnull, -, -, htw₂⟩ :=
    ConvergesWithinOnCompacts.exists_subsequence_timewise
      (I := fun o => I (o.map (σ ∘ κ₁))) hI (hconv.comp_strictMono (hσ.comp hκ₁))
  -- a good time `T ∈ (t₀, b)`
  have hZ : volume ((Icc t₀ b \ (P none).times) ∪ (Icc t₀ b \ A) ∪ N₁ ∪ ⋂ N, E N) = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (measure_mono_null (sdiff_subset_sdiff_left hwin) (P none).null_compl)
      (hconv t₀ b hwin).1) hN₁) hEnull
  obtain ⟨T, hTc, hTZ⟩ := exists_mem_Ioo_notMem_of_null ht₀b hZ
  have hTicc : T ∈ Icc t₀ b := ⟨hTc.1.le, hTc.2.le⟩
  have hTI : T ∈ I none := hwin hTicc
  have hTP : T ∈ (P none).times := by
    by_contra hn
    exact hTZ (Or.inl (Or.inl (Or.inl ⟨hTicc, hn⟩)))
  have hTA : T ∈ A := by
    by_contra hn
    exact hTZ (Or.inl (Or.inl (Or.inr ⟨hTicc, hn⟩)))
  have hTt : T < (t none : ℝ) := hTc.2.trans hbt
  have hTS : T ∈ (P none).times ∩ Iio (t none : ℝ) := ⟨hTP, hTt⟩
  obtain ⟨hev₁, hW₁⟩ := htw₁ T ⟨⟨hTS, hTA, hTicc⟩, fun hn => hTZ (Or.inl (Or.inr hn))⟩
  have hconvT := htw₂ T ⟨hTI, fun hn => hTZ (Or.inr hn)⟩
  -- a window `[a', T]` containing `[a₁, b₁]`
  obtain ⟨a', ha'T, ha'I, hab'⟩ := exists_window_of_subset (T := T) (Y := I none)
    (fun s hs => mem_Iic.2 ((hb₁ hs).trans hTc.1.le)) (subset_rfl : Icc a₁ b₁ ⊆ Icc a₁ b₁)
    (fun s hs => (P none).subset (hab hs).1) hTI
  obtain ⟨-, hconvT₁, hconvT₂⟩ := hconvT a' T (hI.out ha'I hTI)
  -- a shift putting `T` in every truncation and every embedding domain
  have hκ₂t := hκ₂.tendsto_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hκ₂t.eventually hev₁).and hconvT₁)
  let ψ : ℕ → ℕ := fun k => κ₁ (κ₂ (k + N₀))
  have hψ : StrictMono ψ := hκ₁.comp (hκ₂.comp fun _ _ h => Nat.add_lt_add_right h N₀)
  let g' : ℕ → ℕ := σ ∘ ψ
  let C' := C.reindex (Option.map g')
  have hT' : ∀ o : Option ℕ, T ∈ C'.times o := by
    rintro (_ | k)
    · exact ((hN₀ N₀ le_rfl).2.2 ⟨Or.inr rfl, ha'T, le_rfl⟩).2
    · exact (hN₀ (k + N₀) le_add_self).1.2.1.1
  have hTS' : ∀ o : Option ℕ, T ∈ (P (o.map g')).times ∩ Iio (t (o.map g') : ℝ) := by
    rintro (_ | k)
    · exact hTS
    · exact (hN₀ (k + N₀) le_add_self).1.1
  let μ' : ∀ o : Option ℕ,
      ProbabilityMeasure ((P (o.map g')).flow.Slice ⟨T, C'.subset_domain o (hT' o)⟩) :=
    fun o => (kernelFlowFrom (P (o.map g')).flow (t (o.map g')) (y (o.map g'))
      inter_subset_left fun _ hs => hs.2.le).probability ⟨T, hTS' o⟩
  have hshift : Tendsto (fun k => κ₂ (k + N₀)) atTop atTop :=
    hκ₂t.comp (tendsto_add_atTop_nat N₀)
  have hμ' : C'.StrictlyConvergesWithin hT' μ' := by
    rw [StrictlyConvergesWithin, ENNReal.tendsto_nhds_zero]
    intro δ hδ
    filter_upwards [hshift.eventually (hW₁ δ hδ)] with k hk
    exact hk (hTS' (some k)) hTS ⟨⟨hT' (some k), hTA, hTicc⟩, ⟨hT' none, hTA, hTicc⟩⟩
  have hlim' : Tendsto (fun k =>
      (C'.restrictTime (inter_subset_left : A ∩ Icc a' T ⊆ A)).fDistanceWithin (some k) none
        (P ((some k).map g')).conjugate (P none).conjugate ((∅ ∪ {T}) ∩ Icc a' T))
      atTop (𝓝 0) := by
    refine (hconvT₂.comp (tendsto_add_atTop_nat N₀)).congr fun k => ?_
    simp only [Function.comp_apply, fDistanceWithin_restrictTime_reindex]
    rw [show C' = C.reindex (Option.map g') from rfl, fDistanceWithin_restrictTime_reindex]
    rfl
  -- the limit kernel at `T` has finite first moment
  obtain ⟨x₀, hx₀⟩ := exists_wassersteinOnePrimal_dirac_ne_top_of_metricVariance_ne_top
    (μ' none) (by
      have h1 := hH ⟨T, hTP⟩ (t none) hTt.le (y none) (y none)
      rw [edist_self] at h1
      exact ne_top_of_le_ne_top
        (by rw [zero_pow two_ne_zero, zero_add]; exact ENNReal.ofReal_ne_top) h1)
  -- Theorem 6.13 at `T`, on `[a₁, b₁]`
  have hstep := C'.conjugateFlowConvergesWithin_window
    (fun o => (P (o.map g')).conjugate) hT' (J := ∅ ∪ {T}) (Or.inr rfl) ha'T
    ((P none).fullSupport _) hlim' μ' hμ' hx₀
    (S' := fun o => (P (o.map g')).times ∩ Iic T) (fun _ => inter_subset_left)
    (fun _ _ hs => hs.2) hab' (fun _ _ hs => hs.1) (J' := ∅)
    (empty_subset _) (empty_subset _)
  have hagree : ∀ o : Option ℕ, ((P (o.map g')).times ∩ Iio (t (o.map g') : ℝ)) ∩
      (A ∩ Icc a₁ b₁) = ((P (o.map g')).times ∩ Iic T) ∩ (A ∩ Icc a₁ b₁) := by
    intro o
    have hT2 : T < (t (o.map g') : ℝ) := (hTS' o).2
    ext s
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨⟨h1, mem_Iic.2 ((hb₁ h3.2).trans hTc.1.le)⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, lt_of_le_of_lt h2 hT2⟩, h3⟩
  refine ⟨ψ, hψ, lrgltt_congr hstep (empty_inter _) (hagree none)
    (Eventually.of_forall fun n => ⟨hagree (some n), fun s hs hs' =>
      (conjugateFlowFrom_probability_eq _ _ _ (hTS' (some n)) _ _ hs' hs).symm⟩)
    fun s hs hs' => (conjugateFlowFrom_probability_eq _ _ _ (hTS' none) _ _ hs' hs).symm⟩

/-- **Point convergence in a window gives point convergence within the correspondence** (see the
module docstring). The pairs converge on compact time-intervals over an interval limit domain;
the limit pair is fully defined, `H`-concentrated, and the window `(a, c)` lies in its domain. -/
theorem pointConvergesWithin_of_restrictIndexedWindow {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : Correspondence.{u, u} (fun o => (P o).flow) A}
    (hconv : ConvergesWithinOnCompacts P C ∅) (hI : (I none).OrdConnected)
    (hPt : (P none).times = I none) {H : ℝ≥0} (hH : (P none).flow.IsHConcentrated H)
    {a c : ℝ} (hac : Ioo a c ⊆ I none)
    (Y : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ Ioo a c ⊆ I o)).flow.SpaceTime)
    {J : Set ℝ}
    (hY : (restrictIndexedCorrespondence P C (Ioo a c)).PointConvergesWithin
      (fun o => (Y o).time) (fun o => (Y o).point) J)
    (X : ∀ o, (P o).flow.SpaceTime)
    (h0 : ((P none).flow.restrictSpaceTimeEquiv inter_subset_right (Y none)).val = X none)
    (hev : ∀ᶠ k in atTop, ((P (some k)).flow.restrictSpaceTimeEquiv inter_subset_right
      (Y (some k))).val = X (some k)) :
    C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅ := by
  classical
  obtain ⟨htY, hkY⟩ := (pointConvergesWithin_iff _ _ _ _).1 hY
  have ht0 : ((X none).time : ℝ) = (Y none).time := by rw [← h0]; rfl
  have htX : Tendsto (fun n => ((X (some n)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) := by
    rw [ht0]
    exact htY.congr' (hev.mono fun n hn => by
      change _ = ((X (some n)).time : ℝ)
      rw [← hn]
      rfl)
  refine (pointConvergesWithin_iff _ _ _ _).2 ⟨htX, fun a₁ b₁ hab => ?_⟩
  -- the window and the limit time
  have hYw : ((Y none).time : ℝ) ∈ Ioo a c := (Y none).time.2.1.2
  have hat : a < ((X none).time : ℝ) := ht0 ▸ hYw.1
  have htc : ((X none).time : ℝ) < c := ht0 ▸ hYw.2
  obtain ⟨m, ham, hmt, hm⟩ : ∃ m, a ≤ m ∧ m < ((X none).time : ℝ) ∧ Icc a₁ b₁ ⊆ Iic m := by
    by_cases hle : a₁ ≤ b₁
    · exact ⟨max a b₁, le_max_left _ _, max_lt hat (hab ⟨hle, le_rfl⟩).2,
        fun s hs => mem_Iic.2 (hs.2.trans (le_max_right _ _))⟩
    · exact ⟨a, le_rfl, hat, fun s hs => absurd (hs.1.trans hs.2) hle⟩
  obtain ⟨t₀, b, hmt₀, ht₀b, hbt⟩ : ∃ t₀ b : ℝ, m < t₀ ∧ t₀ < b ∧ b < ((X none).time : ℝ) :=
    ⟨(2 * m + (X none).time) / 3, (m + 2 * (X none).time) / 3, by linarith, by linarith,
      by linarith⟩
  have hWac : Icc t₀ b ⊆ Ioo a c := fun s hs =>
    ⟨lt_of_le_of_lt ham (hmt₀.trans_le hs.1), hs.2.trans_lt (hbt.trans htc)⟩
  -- the window convergence on `[t₀, b]`
  have hWin := lrpl_conjugateFlowConvergesWithinOnCompacts_of_restrictIndexed P C (Ioo a c)
    _ _ _ hkY
  have hsub : Icc t₀ b ⊆ ((P none).restrict
      (inter_subset_left : I none ∩ Ioo a c ⊆ I none)).times ∩ Iio ((Y none).time : ℝ) :=
    fun s hs => ⟨⟨⟨hac (hWac hs), hWac hs⟩, by rw [hPt]; exact hac (hWac hs)⟩,
      by rw [← ht0]; exact hs.2.trans_lt hbt⟩
  have hμ := lrgltt_congr (J' := ∅) (hWin t₀ b hsub) rfl
    (S' := fun o => (P o).times ∩ Iio ((X o).time : ℝ)) (hS' := fun _ => inter_subset_left)
    (μ' := fun o => kernelFlowFrom (P o).flow (X o).time (X o).point inter_subset_left
      fun _ hs => hs.2.le) ?_ ?_ ?_
  rotate_left
  · ext s
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨⟨(P none).subset h1, hWac h3.2⟩, h1⟩, by rw [← ht0]; exact h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1.2, by rw [ht0]; exact h2⟩, h3⟩
  · filter_upwards [hev] with n hn
    have htn : ((X (some n)).time : ℝ) = (Y (some n)).time := by rw [← hn]; rfl
    refine ⟨?_, fun s hs hs' => ?_⟩
    · ext s
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨⟨⟨(P (some n)).subset h1, hWac h3.2⟩, h1⟩, by rw [← htn]; exact h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1.2, by rw [htn]; exact h2⟩, h3⟩
    · exact (lrgltt_kernel_restrict (P (some n)).flow inter_subset_right (Y (some n))
        (X (some n)) hn s hs.1 hs'.1 hs.2.le hs'.2.le).symm
  · intro s hs hs'
    exact (lrgltt_kernel_restrict (P none).flow inter_subset_right (Y none) (X none) h0 s
      hs.1 hs'.1 hs.2.le hs'.2.le).symm
  -- below the window
  exact lrgltt_below hconv hI hH (fun o => (X o).time) (fun o => (X o).point) ht₀b hbt
    (fun s hs => hac (hWac hs)) hμ (fun s hs => mem_Iic.2 ((hm hs).trans hmt₀.le)) hab

end RicciFlow.Bamler.Structure
