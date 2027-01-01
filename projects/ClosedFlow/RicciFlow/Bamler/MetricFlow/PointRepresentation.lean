/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointRepresentationKernel
import RicciFlow.Bamler.MetricFlow.PointRepresentationStrict
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems
import RicciFlow.Bamler.MetricFlow.ConjugateFlowDefect
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequence
import RicciFlow.Bamler.MetricFlow.ConjugateFlowHull
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepoint
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric
/-! # Representing points as limits of sequences
Journal Theorem 6.19. Let metric flow pairs over an interval limit domain converge within a
correspondence on compact time-intervals, uniformly over `J`, all flows being H-concentrated for
one `H`. For times `t (some n) → t none` and any point `x` of the limit slice at `t none`, there
are points of the source slices at `t (some n)` converging to `x` within the correspondence,
uniformly over `J` (journal Definition 6.10).

The printed hypothesis `t∞ > inf I∞` is not needed: without earlier limit times the open past of
`t∞` is empty and Definition 6.10 reduces to convergence of the times (journal Remark 6.11).

The proof follows the source for one compact window of the open past and one error: along any
subsequence, time-wise convergence at a time `t'` slightly before `t∞` (Lemma 6.3), an H-center
`y∞` of `x` at `t'`, points `yᵢ` converging strictly to it, the portmanteau bound (6.26), the
reproduction bound (6.27), a selection of `xᵢ` by reproduction, Lemma 3.26 for H-centers of `xᵢ`,
and Theorem 6.13 for the points `yᵢ` give one good index. Since only the source and limit points
enter the error at an index, a subsequence argument shows that eventually every index has a good
point; a diagonal choice over an exhaustion of the open past by compact windows and errors
tending to zero produces ONE sequence for the whole sequence.

**One proof for both notions of convergence.** The argument uses exactly three properties of the
convergence of the pairs: on every compact window of the limit interval the non-ambient times are
null and the retained set is eventually embedded, the within-distances in the correspondence
restricted to the window tend to zero (`ConvergesWithinOnWindows`), and journal Lemma 6.3 holds
along subsequences in this window form (`HasTimewiseSubsequences`). It never needs a compact
interval of the limit interval to lie eventually in the source intervals. Convergence on compact
time-intervals and convergence on the WHOLE limit domain (journal Definition 6.1, as in the
source) both have these properties, so the engines
`ConvergesWithinOnWindows.exists_kernelWindowGood` and
`ConvergesWithinOnWindows.exists_pointConvergesWithinIn` give journal Theorem 6.19 in both
settings, on every compact interval of the closed hull `I∞ ∩ (-∞, t∞)`
(`ConvergesWithinOnCompacts.exists_pointConvergesWithinIn` in `ConjugateFlowHullPoint`, and
`ConvergesWithin.exists_pointConvergesWithinIn`). Under whole-domain convergence the sources may
miss a closed left endpoint of the limit interval (main's endpoint finding,
`TangentFlowLimitEndpointExample`); the closed hull still contains it, and this is the point
convergence in the whole-domain journal Theorem 6.24
(`ConvergesWithin.exists_convergesWithinOnCompacts_tangentFlow`).
-/
open Set Function MeasureTheory MeasureTheory.ProbabilityMeasure Filter Metric
open scoped ENNReal NNReal Topology
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {t : Option ℕ → ℝ} {ht : ∀ o, t o ∈ (P o).times}

variable (C J t ht) in
/-- A point `y` of the source slice at `t (some n)` is good for the limit point `x` on the window
`W` with error `c`: outside a null-measurable exceptional ambient set of volume at most `c`, the
retained times of `J` in `W` are kept, the source and limit flows have the same times in `W`, they
are embedded there, `W` lies before `t (some n)`, and the embedded backward kernels of `y` and `x`
are within `c` in ambient primal transport. -/
def KernelWindowGood (x : (P none).flow.Slice ⟨t none, ht none⟩) (W : Set ℝ) (c : ℝ≥0∞)
    (n : ℕ) (y : (P (some n)).flow.Slice ⟨t (some n), ht (some n)⟩) : Prop :=
  ∃ E : Set ℝ, NullMeasurableSet E volume ∧ E ⊆ A ∧ volume E ≤ c ∧ W ⊆ Iio (t (some n)) ∧
    (∀ s ∈ J ∩ W, s ∈ (P none).times → s ∈ (P (some n)).times ∧ s ∈ A ∧ s ∉ E) ∧
    (∀ s ∈ W, s ∈ A → s ∉ E → (s ∈ (P (some n)).times ↔ s ∈ (P none).times)) ∧
    (∀ s ∈ W, s ∈ A → s ∉ E → s ∈ (P none).times → s ∈ C.commonTimes (some n) none) ∧
    ∀ (s : ℝ) (hc : s ∈ C.commonTimes (some n) none) (hsn : s ≤ t (some n))
      (hs₀ : s ≤ t none), s ∈ W → s ∉ E →
      wassersteinOnePrimal
        (((P (some n)).flow.kernelProbability ⟨s, C.subset_domain _ hc.1⟩
          ⟨t (some n), ht (some n)⟩ hsn y).map (C.embedding (some n) ⟨s, hc.1⟩))
        (((P none).flow.kernelProbability ⟨s, C.subset_domain _ hc.2⟩
          ⟨t none, ht none⟩ hs₀ x).map (C.embedding none ⟨s, hc.2⟩)) ≤ c

/-- A good point at index `n` bounds the defect of convergence (journal Definition 6.7) of the
backward kernels on the open pasts, at index `n`, on every compact window inside `W` and before
`t none`, by the error. -/
theorem conjugateFlowDefect_le_of_kernelWindowGood (xs : ∀ o, (P o).flow.Slice ⟨t o, ht o⟩)
    {W : Set ℝ} {c : ℝ≥0∞} {n : ℕ} (hg : KernelWindowGood C J t ht (xs none) W c n (xs (some n)))
    {a b : ℝ} (hW : Icc a b ⊆ W) (hab : Icc a b ⊆ Iio (t none)) :
    (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).conjugateFlowDefect
      (fun o => (P o).times ∩ Iio (t o)) (fun _ => inter_subset_left)
      (fun o => kernelFlowFrom (P o).flow ⟨t o, ht o⟩ (xs o) inter_subset_left
        fun _ hs => hs.2.le) (J ∩ Icc a b) n ≤ c := by
  obtain ⟨E, hEm, hEA, hvol, hWt, hret, hiff, hcom, hW1⟩ := hg
  have hadm : (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).ConjugateFlowAdmissible
      (fun o => (P o).times ∩ Iio (t o)) (J ∩ Icc a b) n (E ∩ Icc a b) := by
    refine ⟨hEm.inter measurableSet_Icc.nullMeasurableSet, fun s hs => ⟨hEA hs.1, hs.2⟩,
      ?_, ?_, ?_⟩
    · rintro s ⟨⟨hsJ, hsab⟩, hsP, -⟩
      obtain ⟨h1, h2, h3⟩ := hret s ⟨hsJ, hW hsab⟩ hsP
      exact ⟨⟨⟨h1, hWt (hW hsab)⟩, h2, hsab⟩, fun h => h3 h.1⟩
    · ext s
      constructor
      · rintro ⟨⟨⟨hsP, -⟩, hsA, hsab⟩, hsE⟩
        have hsE' : s ∉ E := fun h => hsE ⟨h, hsab⟩
        exact ⟨⟨⟨(hiff s (hW hsab) hsA hsE').mp hsP, hab hsab⟩, hsA, hsab⟩, hsE⟩
      · rintro ⟨⟨⟨hsP, -⟩, hsA, hsab⟩, hsE⟩
        have hsE' : s ∉ E := fun h => hsE ⟨h, hsab⟩
        exact ⟨⟨⟨(hiff s (hW hsab) hsA hsE').mpr hsP, hWt (hW hsab)⟩, hsA, hsab⟩, hsE⟩
    · rintro s ⟨⟨⟨hsP, -⟩, hsA, hsab⟩, hsE⟩
      have hc := hcom s (hW hsab) hsA (fun h => hsE ⟨h, hsab⟩) hsP
      exact ⟨⟨hc.1, hsA, hsab⟩, ⟨hc.2, hsA, hsab⟩⟩
  refine (iInf₂_le (E ∩ Icc a b) hadm).trans
    (max_le ((measure_mono inter_subset_left).trans hvol) ?_)
  refine iSup_le fun s => iSup_le fun hn => iSup_le fun h₀ => iSup_le fun hc =>
    iSup_le fun hsE => ?_
  have hsab : s ∈ Icc a b := hc.1.2.2
  exact hW1 s ⟨hc.1.1, hc.2.1⟩ hn.2.le h₀.2.le (hW hsab) (fun h => hsE ⟨h, hsab⟩)

/-- The elementary choice of the time gap in journal Theorem 6.19: for `0 ≤ Δ ≤ δ` with
`δ = r² min 1 c₀ / (16 (H + 1))`, the H-center radii are at most fractions of `r`. -/
private theorem sqrt_bounds {H r c₀ Δ : ℝ} (hH : 0 ≤ H) (hr : 0 < r) (hc₀ : 0 < c₀)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ r ^ 2 * min 1 c₀ / (16 * (H + 1))) :
    Real.sqrt (H * Δ) ≤ r / 4 ∧ Real.sqrt (2 * (H * Δ)) ≤ r / 2 ∧
      Real.sqrt (4 / c₀ * (H * Δ)) ≤ r / 2 := by
  have hm1 : min 1 c₀ ≤ 1 := min_le_left _ _
  have hmc : min 1 c₀ ≤ c₀ := min_le_right _ _
  have hm0 : 0 < min 1 c₀ := lt_min one_pos hc₀
  have hHΔ : H * Δ ≤ r ^ 2 * min 1 c₀ / 16 := by
    have h1 : H * Δ ≤ H * (r ^ 2 * min 1 c₀ / (16 * (H + 1))) :=
      mul_le_mul_of_nonneg_left hΔ hH
    have h2 : H * (r ^ 2 * min 1 c₀ / (16 * (H + 1))) ≤ r ^ 2 * min 1 c₀ / 16 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg r, hm0, mul_pos (pow_pos hr 2) hm0]
    linarith
  have hHΔ0 : 0 ≤ H * Δ := mul_nonneg hH hΔ0
  have hr2 : r ^ 2 * min 1 c₀ ≤ r ^ 2 := by nlinarith [sq_nonneg r]
  refine ⟨Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩,
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩,
    Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hc₀]
  nlinarith [mul_le_mul_of_nonneg_left hmc (sq_nonneg r)]

variable (P C J) in
/-- Convergence of metric flow pairs within a correspondence on the compact WINDOWS of the limit
interval, uniformly over `J`: on every compact interval of the limit interval the non-ambient
times are null, the part of `J` in it is eventually embedded for the source and limit flows, and
the within-distance in the correspondence restricted to it tends to zero. This is convergence on
compact time-intervals (`ConvergesWithinOnCompacts`) without the inclusion of the interval in the
source intervals; it is what the proof of journal Theorem 6.19 uses, and convergence on the whole
limit domain (journal Definition 6.1) implies it. -/
def ConvergesWithinOnWindows : Prop :=
  ∀ a b : ℝ, Icc a b ⊆ I none →
    volume (Icc a b \ A) = 0 ∧ (∀ᶠ n in atTop, J ∩ Icc a b ⊆ C.commonTimes (some n) none) ∧
      Tendsto (fun n => (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
        (some n) none (P (some n)).conjugate (P none).conjugate (J ∩ Icc a b)) atTop (𝓝 0)

variable (P C J) in
/-- Journal Lemma 6.3 along subsequences, in the window form: every subsequence has a further
subsequence and a null set of limit times outside which the further subsequence converges on
compact windows uniformly over `J ∪ {t'}`. -/
def HasTimewiseSubsequences : Prop :=
  ∀ ns : ℕ → ℕ, StrictMono ns → ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ Z : Set ℝ, volume Z = 0 ∧
    ∀ t' ∈ I none \ Z, ConvergesWithinOnWindows (fun o => P ((o.map κ).map ns))
      ((C.reindex (Option.map ns)).reindex (Option.map κ)) (J ∪ {t'})

/-- Convergence on compact time-intervals is convergence on compact windows. -/
theorem ConvergesWithinOnCompacts.convergesWithinOnWindows (h : ConvergesWithinOnCompacts P C J) :
    ConvergesWithinOnWindows P C J := fun a b hab =>
  ⟨(h a b hab).1, (h a b hab).2.1.mono fun _ hn => hn.2, (h a b hab).2.2⟩

/-- Convergence on the whole limit domain (journal Definition 6.1) is convergence on compact
windows: the comparisons restrict to every window. -/
theorem ConvergesWithin.convergesWithinOnWindows (h : ConvergesWithin P C J) :
    ConvergesWithinOnWindows P C J := fun _ _ hab =>
  ⟨measure_mono_null (sdiff_subset_sdiff_left hab) h.1, h.2.1.mono fun _ hn _ hs => hn hs.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2 (fun _ => bot_le)
      fun _ => fDistanceWithin_restrictWindow_le measurableSet_Icc⟩

/-- Convergence on compact windows passes to every subsequence, in the reindexed
correspondence, with the same retained set. -/
theorem ConvergesWithinOnWindows.comp_strictMono (h : ConvergesWithinOnWindows P C J)
    {g : ℕ → ℕ} (hg : StrictMono g) :
    ConvergesWithinOnWindows (fun o => P (o.map g)) (C.reindex (Option.map g)) J :=
  fun a b hab => ⟨(h a b hab).1, hg.tendsto_atTop.eventually (h a b hab).2.1,
    ((h a b hab).2.2.comp hg.tendsto_atTop).congr fun n =>
      (C.fDistanceWithin_restrictTime_reindex _ (Option.map g) (some n) none _ _ _).symm⟩

/-- Journal Lemma 6.3 on compact time-intervals, in the window form. -/
theorem ConvergesWithinOnCompacts.hasTimewiseSubsequences (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) : HasTimewiseSubsequences P C J := fun ns hns => by
  obtain ⟨κ, hκ, E, -, -, -, hEnull, -, -, htw⟩ :=
    ConvergesWithinOnCompacts.exists_subsequence_timewise (I := fun o => I (o.map ns)) hI
      (h.comp_strictMono hns)
  exact ⟨κ, hκ, ⋂ N, E N, hEnull, fun t' ht' => (htw t' ht').convergesWithinOnWindows⟩

/-- Journal Lemma 6.3 on the whole limit domain, in the window form. -/
theorem ConvergesWithin.hasTimewiseSubsequences (h : ConvergesWithin P C J) :
    HasTimewiseSubsequences P C J := fun ns hns => by
  obtain ⟨κ, hκ, E, -, -, -, hEnull, -, -, htw⟩ :=
    (h.comp_strictMono hns).exists_subsequence_timewise
  exact ⟨κ, hκ, ⋂ N, E N, hEnull, fun t' ht' => (htw t' ht').convergesWithinOnWindows⟩

variable (t ht) in
/-- **The core of journal Theorem 6.19, the engine**, for one compact window `[α, β]` of the open
past of the limit time in the limit interval and one positive error: under convergence on compact
windows with time-wise subsequences, along every subsequence some index has a good point. The
window may reach a closed left endpoint of the limit interval missed by the source intervals. -/
theorem ConvergesWithinOnWindows.exists_kernelWindowGood (h : ConvergesWithinOnWindows P C J)
    (htw : HasTimewiseSubsequences P C J) (hI : (I none).OrdConnected)
 {H : ℝ≥0} (hH : ∀ o, (P o).flow.IsHConcentrated H)
    (htlim : Tendsto (fun n => t (some n)) atTop (𝓝 (t none)))
    (x : (P none).flow.Slice ⟨t none, ht none⟩) {α β : ℝ}
    (hW : Icc α β ⊆ I none ∩ Iio (t none)) {c : ℝ≥0∞} (hc : 0 < c) {ns : ℕ → ℕ}
    (hns : StrictMono ns) : ∃ k y, KernelWindowGood C J t ht x (Icc α β) c (ns k) y := by
  classical
  rcases lt_or_ge β α with hβα | hαβ
  · have hE : Icc α β = ∅ := Icc_eq_empty (not_le.mpr hβα)
    refine ⟨0, Classical.choice ((P (some (ns 0))).nonempty_slice _), ∅, nullMeasurableSet_empty,
      empty_subset _, by rw [measure_empty]; exact bot_le, by rw [hE]; exact empty_subset _,
      ?_, ?_, ?_, ?_⟩
    · intro s hs
      rw [hE, inter_empty] at hs
      exact absurd hs (notMem_empty s)
    · intro s hs
      rw [hE] at hs
      exact absurd hs (notMem_empty s)
    · intro s hs
      rw [hE] at hs
      exact absurd hs (notMem_empty s)
    · intro s _ _ _ hs
      rw [hE] at hs
      exact absurd hs (notMem_empty s)
  have hβ : β ∈ I none ∩ Iio (t none) := hW ⟨hαβ, le_rfl⟩
  have hα : α ∈ I none := (hW ⟨le_rfl, hαβ⟩).1
  have htI : t none ∈ I none := (P none).subset (ht none)
  -- the radius `r`, with `6 r` at most the error
  set c' : ℝ≥0∞ := min c 1 with hc'_def
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hc'top : c' ≠ ∞ := ((min_le_right c 1).trans_lt ENNReal.one_lt_top).ne
  have hc'c : c' ≤ c := min_le_left c 1
  set r : ℝ := c'.toReal / 6 with hr_def
  have hr : 0 < r := div_pos (ENNReal.toReal_pos hc'0.ne' hc'top) (by norm_num)
  have h6r : ENNReal.ofReal (6 * r) = c' := by
    rw [hr_def, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), ENNReal.ofReal_toReal hc'top]
  -- the positive mass of the terminal `r`-ball around `x`
  set m₀ : ℝ≥0∞ := ((P none).conjugate.probability ⟨t none, ht none⟩ :
    Measure ((P none).flow.Slice ⟨t none, ht none⟩)) (ball x r) with hm₀_def
  have hm₀ : 0 < m₀ := (Measure.mem_support_iff_forall x).mp
    (((P none).fullSupport _).symm ▸ mem_univ x) _ (ball_mem_nhds x hr)
  have hm₀top : m₀ ≠ ∞ := measure_ne_top _ _
  set c₀ : ℝ := m₀.toReal with hc₀_def
  have hc₀ : 0 < c₀ := ENNReal.toReal_pos hm₀.ne' hm₀top
  -- the time gap `ε`
  set δ : ℝ := r ^ 2 * min 1 c₀ / (16 * ((H : ℝ) + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  set ε : ℝ := min (min r (t none - β)) δ with hε_def
  have hε : 0 < ε := lt_min (lt_min hr (sub_pos.mpr hβ.2)) hδ
  have hεδ : ε ≤ δ := min_le_right _ _
  -- Lemma 6.3 along the subsequence, and a time-wise time `t'` just before `t none`
  obtain ⟨κ, hκ, Z, hZnull, htw⟩ := htw ns hns
  have hβt : Icc β (t none) ⊆ I none := hI.out hβ.1 htI
  have hZ : volume ((I none \ (P none).times) ∪ (Icc β (t none) \ A) ∪ Z) = 0 :=
    measure_union_null (measure_union_null (P none).null_compl (h β (t none) hβt).1) hZnull
  obtain ⟨t', ht'mem, ht'Z⟩ := exists_mem_Ioo_notMem_of_null (max_lt hβ.2 (sub_lt_self _ hε)) hZ
  have hβt' : β < t' := (le_max_left _ _).trans_lt ht'mem.1
  have ht'ε : t none - ε < t' := (le_max_right _ _).trans_lt ht'mem.1
  have ht'lt : t' < t none := ht'mem.2
  have ht'I : t' ∈ I none := hβt ⟨hβt'.le, ht'lt.le⟩
  have ht'P : t' ∈ (P none).times := by
    by_contra hn
    exact ht'Z (Or.inl (Or.inl ⟨ht'I, hn⟩))
  have ht'A : t' ∈ A := by
    by_contra hn
    exact ht'Z (Or.inl (Or.inr ⟨⟨hβt'.le, ht'lt.le⟩, hn⟩))
  have hconv := htw t' ⟨ht'I, fun hn => ht'Z (Or.inr hn)⟩
  have hsing : Icc t' t' ⊆ I none := by
    rw [Icc_self]
    exact singleton_subset_iff.mpr ht'I
  have hg₁ : Tendsto (fun k => ns (κ k)) atTop atTop := (hns.comp hκ).tendsto_atTop
  have hev₁ : ∀ᶠ k in atTop, t' ∈ C.commonTimes (some (ns (κ k))) none := by
    filter_upwards [(hconv t' t' hsing).2.1] with k hk
    exact hk ⟨Or.inr rfl, le_rfl, le_rfl⟩
  have hev₂ : ∀ᶠ k in atTop, t' < t (some (ns (κ k))) :=
    (htlim.comp hg₁).eventually (lt_mem_nhds ht'lt)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev₁.and hev₂)
  -- shift so that `t'` is embedded for every flow
  let g' : ℕ → ℕ := fun k => k + N₀
  have hshift : StrictMono g' := fun a b hab => Nat.add_lt_add_right hab N₀
  have h₃ := hconv.comp_strictMono hshift
  let C₃ := ((C.reindex (Option.map ns)).reindex (Option.map κ)).reindex (Option.map g')
  have hT : ∀ o, t' ∈ C₃.times o := by
    rintro (_ | k)
    · exact (hN₀ N₀ le_rfl).1.2
    · exact (hN₀ (k + N₀) le_add_self).1.1
  -- strict convergence of the distinguished probabilities at `t'`
  have hstrict : C₃.StrictlyConvergesWithin hT (fun o =>
      (P (Option.map ns (Option.map κ (Option.map g' o)))).conjugate.probability
        ⟨t', C₃.subset_domain o (hT o)⟩) := by
    have h1 := ((conjugateFlowConvergesWithin_of_tendsto _
      (fun o => (P (Option.map ns (Option.map κ (Option.map g' o)))).conjugate)
      (h₃ t' t' hsing).2.2).eventually_wassersteinOnePrimal_le (t := t')
      ⟨Or.inr rfl, le_rfl, le_rfl⟩).2
    rw [StrictlyConvergesWithin, ENNReal.tendsto_nhds_zero]
    intro δ' hδ'
    filter_upwards [h1 δ' hδ'] with k hk
    exact hk (C₃.subset_domain _ (hT (some k))) (C₃.subset_domain _ (hT none))
      ⟨⟨hT (some k), ht'A, le_rfl, le_rfl⟩, ⟨hT none, ht'A, le_rfl, le_rfl⟩⟩
  -- an H-center `yL` of `x` at `t'` and points `ys k` converging strictly to it
  obtain ⟨yL, hyL⟩ := (P none).flow.exists_isHCenter (hH none) ⟨t', ht'P⟩ ⟨t none, ht none⟩
    ht'lt.le x
  obtain ⟨ys, hys⟩ := C₃.exists_tendsto_embedding_of_strictlyConvergesWithin hT _ hstrict
    ((P none).fullSupport _) yL
  let y₃ : ∀ o, (P (Option.map ns (Option.map κ (Option.map g' o)))).flow.Slice
      ⟨t', C₃.subset_domain o (hT o)⟩ := fun o => match o with
    | none => yL
    | some k => ys k
  -- Theorem 6.13 for the points `ys k` on the window `[α, β]`
  have hαt' : Icc α t' ⊆ I none := hI.out hα ht'I
  have hJW : J ∩ Icc α β ⊆ (P none).times := by
    obtain ⟨n₀, hn₀⟩ := (h α β fun s hs => (hW hs).1).2.1.exists
    exact fun s hs => C.subset_domain none (hn₀ hs).2
  have hY := C₃.conjugateFlowConvergesWithin_window
    (fun o => (P (Option.map ns (Option.map κ (Option.map g' o)))).conjugate) hT
    (J := J ∪ {t'}) (Or.inr rfl) (hαβ.trans hβt'.le) ((P none).fullSupport _)
    (h₃ α t' hαt').2.2 (fun o => (Measure.dirac (y₃ o)).toProbabilityMeasure)
    ((C₃.strictlyConvergesWithin_dirac_iff hT y₃).mpr hys) (x₀ := yL)
    (by rw [wassersteinOnePrimal_dirac_dirac_of_borel]; exact edist_ne_top _ _)
    (S' := fun o => (P (Option.map ns (Option.map κ (Option.map g' o)))).times ∩ Iic t')
    (fun _ => inter_subset_left) (fun _ => inter_subset_right) (a := α) (b := β)
    (Icc_subset_Icc_right hβt'.le) (fun _ _ hs => hs.1) (J' := J ∩ Icc α β)
    (inter_subset_inter_left _ subset_union_left) (fun s hs => ⟨hJW hs, hs.2.2.trans hβt'.le⟩)
  obtain ⟨-, -, EY, hEY, hgoodY, hvolY, hW1Y⟩ := hY
  -- journal (6.27) at `t'`, and the portmanteau bound (6.26) for the points `ys k`
  have hΔ : t none - t' ≤ δ := by linarith
  obtain ⟨hs1, hs2, -⟩ := sqrt_bounds (NNReal.coe_nonneg H) hr hc₀ (sub_nonneg.mpr ht'lt.le) hΔ
  have h627 : 2⁻¹ * m₀ ≤ ((P none).conjugate.probability ⟨t', ht'P⟩ :
      Measure ((P none).flow.Slice ⟨t', ht'P⟩)) (ball yL (2 * r)) :=
    (P none).flow.inv_two_mul_measure_ball_le_of_isHCenter (hH none) (P none).conjugate
      ⟨t', ht'P⟩ ⟨t none, ht none⟩ ht'lt.le hyL (by
        change 2 * Real.sqrt ((H : ℝ) * (t none - t')) +
          Real.sqrt (2 * ((H : ℝ) * (t none - t'))) ≤ r
        linarith)
  have hquarter : 4⁻¹ * m₀ < 2⁻¹ * m₀ :=
    ENNReal.mul_lt_mul_left hm₀.ne' hm₀top (ENNReal.inv_lt_inv.mpr (by norm_num))
  have h626 := C₃.eventually_lt_measure_ball_of_strictlyConvergesWithin hT _ hstrict y₃ hys
    (ρ := 2 * r) (ρ' := 3 * r) (by linarith) (hquarter.trans_le h627)
  -- one index of the subsequence where all eventual statements hold
  have hrpos : (0 : ℝ≥0∞) < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  have hev₃ : ∀ᶠ k in atTop, t (some (ns (κ (k + N₀)))) < t' + ε :=
    ((htlim.comp hg₁).comp (tendsto_add_atTop_nat N₀)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨k, hk626, hkgood, hkvol, hkW1, hkΔ⟩ := (h626.and (hgoodY.and
    ((hvolY.eventually (ge_mem_nhds hrpos)).and ((hW1Y _ hrpos).and hev₃)))).exists
  -- the source index, the selection of `xk` by reproduction, and an H-center `zk` of it
  have htn : t' < t (some (ns (κ (k + N₀)))) := (hN₀ (k + N₀) le_add_self).2
  have ht'n : t' ∈ (P (some (ns (κ (k + N₀))))).times :=
    C.subset_domain _ (hN₀ (k + N₀) le_add_self).1.1
  obtain ⟨xk, hxk⟩ := (P (some (ns (κ (k + N₀))))).flow.exists_lt_kernel_apply
    (P (some (ns (κ (k + N₀))))).conjugate ⟨t', ht'n⟩
    ⟨t (some (ns (κ (k + N₀)))), ht (some (ns (κ (k + N₀))))⟩ htn.le measurableSet_ball hk626
  obtain ⟨zk, hzk⟩ := (P (some (ns (κ (k + N₀))))).flow.exists_isHCenter (hH _) ⟨t', ht'n⟩
    ⟨t (some (ns (κ (k + N₀)))), ht (some (ns (κ (k + N₀))))⟩ htn.le xk
  have hinv : (ENNReal.ofReal (4 / c₀))⁻¹ = 4⁻¹ * m₀ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), hc₀_def,
      ENNReal.ofReal_toReal hm₀top, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
  have hdist := (P (some (ns (κ (k + N₀))))).flow.dist_lt_of_isHCenter_of_inv_lt ⟨t', ht'n⟩
    ⟨t (some (ns (κ (k + N₀)))), ht (some (ns (κ (k + N₀))))⟩ htn.le hzk
    (by positivity : (0 : ℝ) < 4 / c₀) (hinv ▸ hxk)
  have hΔk : t (some (ns (κ (k + N₀)))) - t' ≤ δ := by linarith
  obtain ⟨hk1, -, hk3⟩ := sqrt_bounds (NNReal.coe_nonneg H) hr hc₀ (sub_nonneg.mpr htn.le) hΔk
  have hdist' : dist zk (ys k) <
      3 * r + Real.sqrt (4 / c₀ * ((H : ℝ) * (t (some (ns (κ (k + N₀)))) - t'))) := hdist
  have hrc : ENNReal.ofReal r ≤ c := by
    calc ENNReal.ofReal r ≤ ENNReal.ofReal (6 * r) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = c' := h6r
      _ ≤ c := hc'c
  -- the good point at the source index `ns (κ (k + N₀))`
  refine ⟨κ (k + N₀), xk, EY k, (hEY k).1, fun s hs => ((hEY k).2 hs).1, hkvol.trans hrc,
    fun s hs => hs.2.trans_lt (hβt'.trans htn), ?_, ?_, ?_, ?_⟩
  · intro s hs hsP
    have h1 := hkgood.1 ⟨hs, hsP, mem_Iic.mpr (hs.2.2.trans hβt'.le)⟩
    exact ⟨h1.1.1.1, h1.1.2.1, h1.2⟩
  · intro s hsW hsA hsE
    have hst : s ∈ Iic t' := mem_Iic.mpr (hsW.2.trans hβt'.le)
    have h1 := Set.ext_iff.mp hkgood.2.1 s
    exact ⟨fun hn => (h1.mp ⟨⟨⟨hn, hst⟩, hsA, hsW⟩, hsE⟩).1.1.1,
      fun hn => (h1.mpr ⟨⟨⟨hn, hst⟩, hsA, hsW⟩, hsE⟩).1.1.1⟩
  · intro s hsW hsA hsE hsP
    have h1 := hkgood.2.2 ⟨⟨⟨hsP, mem_Iic.mpr (hsW.2.trans hβt'.le)⟩, hsA, hsW⟩, hsE⟩
    exact ⟨h1.1.1, h1.2.1⟩
  · intro s hc hsn hs₀ hsW hsE
    have hst' : s ≤ t' := hsW.2.trans hβt'.le
    have hsn' : s ∈ (P (some (ns (κ (k + N₀))))).times := C.subset_domain _ hc.1
    have hs0' : s ∈ (P none).times := C.subset_domain _ hc.2
    have hsA : s ∈ A := C.subset_ambient _ hc.1
    have hiso_n := C.isometry_embedding (some (ns (κ (k + N₀)))) ⟨s, hc.1⟩
    have hiso_0 := C.isometry_embedding none ⟨s, hc.2⟩
    -- the kernels of the points `ys k` and `yL`
    let K₂ := (P (some (ns (κ (k + N₀))))).flow.kernelProbability ⟨s, hsn'⟩ ⟨t', ht'n⟩ hst'
      (ys k)
    let K₃ := (P none).flow.kernelProbability ⟨s, hs0'⟩ ⟨t', ht'P⟩ hst' yL
    -- Theorem 6.13 for the points `ys k`
    have hA2 : wassersteinOnePrimal (K₂.map (C.embedding (some (ns (κ (k + N₀)))) ⟨s, hc.1⟩))
        (K₃.map (C.embedding none ⟨s, hc.2⟩)) ≤ ENNReal.ofReal r := by
      have hY1 : wassersteinOnePrimal
          (((P (some (ns (κ (k + N₀))))).flow.conjugateFlowFrom ⟨t', ht'n⟩
            (Measure.dirac (ys k)).toProbabilityMeasure
            (S := (P (some (ns (κ (k + N₀))))).times ∩ Iic t') inter_subset_left
            (fun _ hq => hq.2)).probability ⟨s, hsn', hst'⟩ |>.map
              (C.embedding (some (ns (κ (k + N₀)))) ⟨s, hc.1⟩))
          (((P none).flow.conjugateFlowFrom ⟨t', ht'P⟩ (Measure.dirac yL).toProbabilityMeasure
            (S := (P none).times ∩ Iic t') inter_subset_left
            (fun _ hq => hq.2)).probability ⟨s, hs0', hst'⟩ |>.map
              (C.embedding none ⟨s, hc.2⟩)) ≤ ENNReal.ofReal r :=
        hkW1 s ⟨hsn', hst'⟩ ⟨hs0', hst'⟩ ⟨⟨hc.1, hsA, hsW⟩, ⟨hc.2, hsA, hsW⟩⟩ hsE
      have h2 : ((P (some (ns (κ (k + N₀))))).flow.conjugateFlowFrom ⟨t', ht'n⟩
          (Measure.dirac (ys k)).toProbabilityMeasure
          (S := (P (some (ns (κ (k + N₀))))).times ∩ Iic t') inter_subset_left
          (fun _ hq => hq.2)).probability ⟨s, hsn', hst'⟩ = K₂ :=
        conjugateFlowFrom_dirac_probability _ _ _ _ _ _
      have h3 : ((P none).flow.conjugateFlowFrom ⟨t', ht'P⟩
          (Measure.dirac yL).toProbabilityMeasure (S := (P none).times ∩ Iic t')
          inter_subset_left (fun _ hq => hq.2)).probability ⟨s, hs0', hst'⟩ = K₃ :=
        conjugateFlowFrom_dirac_probability _ _ _ _ _ _
      rw [h2, h3] at hY1
      exact hY1
    -- the source points `xk` and `ys k`, through the H-center `zk`
    have hA1 : wassersteinOnePrimal
        (((P (some (ns (κ (k + N₀))))).flow.kernelProbability ⟨s, hsn'⟩
          ⟨t (some (ns (κ (k + N₀)))), ht _⟩ hsn xk).map
            (C.embedding (some (ns (κ (k + N₀)))) ⟨s, hc.1⟩))
        (K₂.map (C.embedding (some (ns (κ (k + N₀)))) ⟨s, hc.1⟩)) ≤
          ENNReal.ofReal (r / 4) + ENNReal.ofReal (3 * r + r / 2) := by
      rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hiso_n]
      refine ((P (some (ns (κ (k + N₀))))).flow.wassersteinOnePrimal_kernel_le_of_isHCenter
        ⟨s, hsn'⟩ ⟨t', ht'n⟩ ⟨t (some (ns (κ (k + N₀)))), ht _⟩ hst' htn.le hzk (ys k)).trans
        (add_le_add (ENNReal.ofReal_le_ofReal hk1) ?_)
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    -- the limit points `yL` and `x`
    have hA3 : wassersteinOnePrimal (K₃.map (C.embedding none ⟨s, hc.2⟩))
        (((P none).flow.kernelProbability ⟨s, hs0'⟩ ⟨t none, ht none⟩ hs₀ x).map
          (C.embedding none ⟨s, hc.2⟩)) ≤ ENNReal.ofReal (r / 4) := by
      rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hiso_0, wassersteinOnePrimal_comm]
      refine ((P none).flow.wassersteinOnePrimal_kernel_le_of_isHCenter ⟨s, hs0'⟩ ⟨t', ht'P⟩
        ⟨t none, ht none⟩ hst' ht'lt.le hyL yL).trans ?_
      rw [edist_self, add_zero]
      exact ENNReal.ofReal_le_ofReal hs1
    refine ((wassersteinOnePrimal_map_triangle _ K₂ _ hiso_n hiso_n hiso_0).trans
      (add_le_add_right
        (wassersteinOnePrimal_map_triangle K₂ K₃ _ hiso_n hiso_0 hiso_0) _)).trans
      ((add_le_add hA1 (add_le_add hA2 hA3)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    calc ENNReal.ofReal (r / 4 + (3 * r + r / 2) + (r + r / 4))
        ≤ ENNReal.ofReal (6 * r) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = c' := h6r
      _ ≤ c := hc'c

variable (t ht) in
/-- The core of journal Theorem 6.19, for one compact window `[α, β]` of the open past of the limit
time and one positive error: along every subsequence some index has a good point. -/
theorem ConvergesWithinOnCompacts.exists_kernelWindowGood (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) {H : ℝ≥0} (hH : ∀ o, (P o).flow.IsHConcentrated H)
    (htlim : Tendsto (fun n => t (some n)) atTop (𝓝 (t none)))
    (x : (P none).flow.Slice ⟨t none, ht none⟩) {α β : ℝ}
    (hW : Icc α β ⊆ I none ∩ Iio (t none)) {c : ℝ≥0∞} (hc : 0 < c) {ns : ℕ → ℕ}
    (hns : StrictMono ns) : ∃ k y, KernelWindowGood C J t ht x (Icc α β) c (ns k) y :=
  h.convergesWithinOnWindows.exists_kernelWindowGood t ht (h.hasTimewiseSubsequences hI) hI hH
    htlim x hW hc hns

variable (t ht) in
/-- The core of journal Theorem 6.19 under convergence on the WHOLE limit domain (journal
Definition 6.1), for one compact window `[α, β]` of the open past of the limit time in the limit
interval and one positive error: along every subsequence some index has a good point. The window
may reach a closed left endpoint of the limit interval that the source intervals miss. -/
theorem ConvergesWithin.exists_kernelWindowGood (h : ConvergesWithin P C J)
    (hI : (I none).OrdConnected) {H : ℝ≥0} (hH : ∀ o, (P o).flow.IsHConcentrated H)
    (htlim : Tendsto (fun n => t (some n)) atTop (𝓝 (t none)))
    (x : (P none).flow.Slice ⟨t none, ht none⟩) {α β : ℝ}
    (hW : Icc α β ⊆ I none ∩ Iio (t none)) {c : ℝ≥0∞} (hc : 0 < c) {ns : ℕ → ℕ}
    (hns : StrictMono ns) : ∃ k y, KernelWindowGood C J t ht x (Icc α β) c (ns k) y :=
  h.convergesWithinOnWindows.exists_kernelWindowGood t ht h.hasTimewiseSubsequences hI hH htlim x
    hW hc hns

variable (t ht) in
/-- **Journal Theorem 6.19, the engine**: let metric flow pairs over an interval limit domain
converge within a correspondence on compact windows, uniformly over `J`, with time-wise
subsequences (journal Lemma 6.3), all flows being H-concentrated for one `H`. For times
`t (some n)` of the source flows converging to a time `t none` of the limit flow, every point `x`
of the limit slice at `t none` is the limit within the correspondence, uniformly over `J`, of
points of the source slices at `t (some n)`, on every compact interval of the closed hull
`I none ∩ Iio (t none)`. The diagonal choice runs over an exhaustion of the hull by compact
windows. -/
theorem ConvergesWithinOnWindows.exists_pointConvergesWithinIn
    (h : ConvergesWithinOnWindows P C J) (htw : HasTimewiseSubsequences P C J)
    (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H)
    (htlim : Tendsto (fun n => t (some n)) atTop (𝓝 (t none)))
    (x : (P none).flow.Slice ⟨t none, ht none⟩) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t o, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t o, ht o⟩) xs J (I none ∩ Iio (t none)) := by
  classical
  obtain ⟨a, b, -, -, hsub, hcof⟩ := (hI.inter ordConnected_Iio).exists_Icc_exhaustion
  let c (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((m : ℝ) + 1))
  have hc (m : ℕ) : 0 < c m := ENNReal.ofReal_pos.mpr Nat.one_div_pos_of_nat
  have hctend : Tendsto c atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  have hclaim (m : ℕ) : ∀ᶠ n in atTop,
      ∃ y, KernelWindowGood C J t ht x (Icc (a m) (b m)) (c m) n y := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop hcon
    obtain ⟨k, y, hy⟩ := h.exists_kernelWindowGood t ht htw hI hH htlim x (hsub m) (hc m) hns
    exact hbad k ⟨y, hy⟩
  choose N hN using fun m => eventually_atTop.mp (hclaim m)
  let φ (n : ℕ) : ℕ := Nat.findGreatest (fun m => N m ≤ n) n
  have hφN (n : ℕ) (hn : N 0 ≤ n) : N (φ n) ≤ n :=
    Nat.findGreatest_spec (P := fun m => N m ≤ n) (Nat.zero_le n) hn
  have hφ : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    exact ⟨max M (N M), fun n hn =>
      Nat.le_findGreatest (P := fun m => N m ≤ n) ((le_max_left _ _).trans hn)
        ((le_max_right _ _).trans hn)⟩
  let ys (n : ℕ) : (P (some n)).flow.Slice ⟨t (some n), ht (some n)⟩ :=
    if hg : ∃ y, KernelWindowGood C J t ht x (Icc (a (φ n)) (b (φ n))) (c (φ n)) n y then
      hg.choose
    else Classical.choice ((P (some n)).nonempty_slice _)
  have hys (n : ℕ) (hn : N 0 ≤ n) :
      KernelWindowGood C J t ht x (Icc (a (φ n)) (b (φ n))) (c (φ n)) n (ys n) := by
    have hg := hN (φ n) n (hφN n hn)
    simp only [ys, hg, ↓reduceDIte]
    exact hg.choose_spec
  let xs : ∀ o, (P o).flow.Slice ⟨t o, ht o⟩ := fun o => match o with
    | none => x
    | some n => ys n
  refine ⟨xs, rfl, (pointConvergesWithinIn_iff C _ xs J _).mpr ⟨htlim, fun a' b' hab => ?_⟩⟩
  rw [conjugateFlowConvergesWithin_iff_defect]
  have habI : Icc a' b' ⊆ I none := fun s hs => (hab hs).1
  obtain ⟨n₀, hn₀⟩ := (h a' b' habI).2.1.exists
  refine ⟨fun s hs => ⟨C.subset_domain none (hn₀ hs).2, (hab hs.2).2⟩, ?_, ?_⟩
  · rcases lt_or_ge b' a' with hba | hab'
    · refine Eventually.of_forall fun n s hs => absurd hs.2 ?_
      rw [Icc_eq_empty (not_le.mpr hba)]
      exact notMem_empty s
    · have hb' : b' < t none := (hab ⟨hab', le_rfl⟩).2
      filter_upwards [(h a' b' habI).2.1, htlim.eventually (lt_mem_nhds hb')] with n hn hbn
      intro s hs
      exact ⟨C.subset_domain _ (hn hs).1, lt_of_le_of_lt hs.2.2 hbn⟩
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
      ((hcof a' b' hab).and (hctend.eventually (ge_mem_nhds hε)))
    filter_upwards [hφ.eventually_ge_atTop m₀, eventually_ge_atTop (N 0)] with n hn hn0
    exact (conjugateFlowDefect_le_of_kernelWindowGood xs (hys n hn0) (hm₀ (φ n) hn).1
      fun s hs => (hab hs).2).trans (hm₀ (φ n) hn).2

variable (t ht) in
/-- Journal Theorem 6.19: let metric flow pairs over an interval limit domain converge within a
correspondence on compact time-intervals, uniformly over `J`, all flows being H-concentrated for
one `H`. For times `t (some n)` of the source flows converging to a time `t none` of the limit
flow, every point `x` of the limit slice at `t none` is the limit within the correspondence,
uniformly over `J`, of points of the source slices at `t (some n)` (journal Definition 6.10).
No earlier limit time is needed: without one, Definition 6.10 is convergence of the times. -/
theorem ConvergesWithinOnCompacts.exists_pointConvergesWithin
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H)
    (htlim : Tendsto (fun n => t (some n)) atTop (𝓝 (t none)))
    (x : (P none).flow.Slice ⟨t none, ht none⟩) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t o, ht o⟩, xs none = x ∧
      C.PointConvergesWithin (fun o => ⟨t o, ht o⟩) xs J := by
  obtain ⟨xs, hxs, hpt⟩ := h.convergesWithinOnWindows.exists_pointConvergesWithinIn t ht
    (h.hasTimewiseSubsequences hI) hI hH htlim x
  exact ⟨xs, hxs, hpt.pointConvergesWithin fun s hs => ⟨(P none).subset hs.1, hs.2⟩⟩

variable (t ht) in
/-- **Journal Theorem 6.19 from convergence on the whole limit domain**, on the closed hull: let
metric flow pairs over an interval limit domain converge within a correspondence on the whole
limit domain (journal Definition 6.1, as in the source), uniformly over `J`, all flows being
H-concentrated for one `H`. For times `t (some n)` of the source flows converging to a time
`t none` of the limit flow, every point `x` of the limit slice at `t none` is the limit within
the correspondence, uniformly over `J`, of points of the source slices at `t (some n)`, on every
compact interval of `I none ∩ Iio (t none)`, including the intervals that reach a closed left
endpoint of `I none` missed by every source interval. -/
theorem ConvergesWithin.exists_pointConvergesWithinIn (h : ConvergesWithin P C J)
    (hI : (I none).OrdConnected) {H : ℝ≥0} (hH : ∀ o, (P o).flow.IsHConcentrated H)
    (htlim : Tendsto (fun n => t (some n)) atTop (𝓝 (t none)))
    (x : (P none).flow.Slice ⟨t none, ht none⟩) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t o, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t o, ht o⟩) xs J (I none ∩ Iio (t none)) :=
  h.convergesWithinOnWindows.exists_pointConvergesWithinIn t ht h.hasTimewiseSubsequences hI hH
    htlim x
end Bamler.MetricFlowPair
