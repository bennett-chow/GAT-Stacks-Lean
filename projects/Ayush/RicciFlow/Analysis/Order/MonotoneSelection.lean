/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Order.SqrtModulusSelection
import RicciFlow.Topology.Order.RightLimWithin
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
/-!
# Selection and `L¹` compactness for monotone functions

Let `I ⊆ ℝ` be an interval (an `OrdConnected` set) and consider non-decreasing functions
`f : I → [0, 1]`, encoded as `f : ℝ → ℝ` with `MonotoneOn f I` and `MapsTo f I (Icc 0 1)`.
When `I` is a bounded interval, these functions, up to equality almost everywhere on `I`, form a
compact subset of `L¹(I)`. This file formalizes the monotone-function analogy of Remark 7.8, which
follows Theorem 7.7 in Bamler, *Compactness theory of the space of super Ricci flows*. The remark
compares four facts about such functions with Theorems 7.4, 7.6 and 7.7 of the paper.

Numbering: theorem and remark numbers in this file are the journal numbering (arXiv v2: Thms 7.4,
7.6, 7.8; the remark is 7.10). Source: `library/01-Ricci-Flow/Bamler/2020-Trilogy/`
`02-Super-Ricci-Flow-Compactness/source/synthflow31-arxiv-2.tex` (arXiv v2), lines 4269–4279.

## Main results

* (R1, the analogue of Theorem 7.7) `exists_subseq_tendsto_of_monotoneOn`, **Helly's selection
  theorem**: every sequence has a subsequence converging at *every* point of `I` to a
  non-decreasing `[0, 1]`-valued limit. Here `I` may be any interval, even unbounded or degenerate.
  The remark's last claim, a *further* subsequence of an `L¹`-convergent sequence that converges at
  every point to a representative of the `L¹` limit, is
  `MonotoneOn.exists_subseq_tendsto_of_tendsto_eLpNorm_one`.
* (R2, determination off a countable set)
  `tendsto_apply_of_monotoneOn_of_tendsto_eLpNorm_one`: if non-decreasing `f i → g` in `L¹(I)`
  along any filter, then `f i t → g t` at every *interior* point `t` of `I` at which `g` is
  continuous. Neither `g` nor the `f i` need to be bounded, and `g` need not be monotone.
  Endpoints are genuinely exceptional: at the bottom (top) of `I` only the upper (lower) half of
  the convergence survives. See `eventually_apply_lt_of_monotoneOn_of_tendsto_eLpNorm_one` and
  `eventually_lt_apply_of_monotoneOn_of_tendsto_eLpNorm_one`. For monotone `g`, the discontinuity
  set is countable by Mathlib's `MonotoneOn.countable_not_continuousWithinAt`, and
  `MonotoneOn.exists_countable_tendsto_apply_of_tendsto_eLpNorm_one` packages the result: one
  countable set `Q`, depending only on `g` and `I` (the discontinuities of `g` and the endpoints of
  `I`), such that `g` is continuous off `Q` and every non-decreasing sequence converging to `g` in
  `L¹(I)` converges at every point of `I \ Q`. By `MonotoneOn.eq_of_ae_eq_of_continuousAt`, the
  value at such a point is the same for every monotone representative.
* (R3, the analogue of Theorem 7.4) `isCompact_setOf_ae_eq_monotoneOn`, **`L¹` compactness**: for
  a bounded interval `I`, the classes in `Lp ℝ 1 (volume.restrict I)` represented by
  non-decreasing `[0, 1]`-valued functions form a compact set.
* (R4, the analogue of Theorem 7.6) `Function.rightLimWithin` (in
  `RicciFlow.Topology.Order.RightLimWithin`) and
  `MonotoneOn.exists_countable_tendsto_rightLimWithin_of_tendsto_eLpNorm_one`, the **right-limit
  representative**: for non-decreasing `g`, `rightLimWithin g I` is the right limit of `g` within
  `I`, and `g t` at the top `t` of `I`. It is monotone and right-continuous within `I`, keeps the
  values of `g` in `[m, M]`, and agrees with `g` off a countable set, hence almost everywhere
  (`MonotoneOn.rightLimWithin_ae_eq`). Every sequence of non-decreasing functions converging to `g`
  in `L¹(I)` converges to `rightLimWithin g I` in `L¹(I)`, and pointwise off one countable set
  depending only on `g` and `I`.
* `exists_subseq_tendsto_of_monotoneOn_of_isBounded` assembles R1, R3 and R4 for one subsequence
  of a given sequence.

The Helly limit and the right-continuous representative represent the same `L¹` class. They can
differ at the countably many jump points, and this is the difference between Theorems 7.6 and 7.7
in the paper.

## Implementation notes

The pointwise selection is the case `H = 0` of the repository's
`Real.exists_subseq_tendsto_of_sqrt_modulus`. The right-limit representative uses Mathlib's
`Function.rightLim` on the subtype `I`, whose order topology agrees with the subspace topology
because `I` is `OrdConnected`. `L¹` convergence of functions is expressed with
`eLpNorm (f i - g) 1 (volume.restrict I)`.
-/

open Set Filter MeasureTheory Topology

/-! ### Pointwise selection -/

/-- **Helly's selection theorem.** A sequence of non-decreasing functions from an interval
`I ⊆ ℝ` to `[0, 1]` has a subsequence converging at every point of `I`. The limit is again
non-decreasing with values in `[0, 1]`. The interval may be empty, degenerate or unbounded. -/
theorem exists_subseq_tendsto_of_monotoneOn {I : Set ℝ} [I.OrdConnected] {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, MonotoneOn (f n) I) (hf01 : ∀ n, MapsTo (f n) I (Icc 0 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → ℝ, MonotoneOn g I ∧ MapsTo g I (Icc 0 1) ∧
      ∀ t ∈ I, Tendsto (fun n => f (φ n) t) atTop (𝓝 (g t)) := by
  classical
  obtain ⟨φ, hφ, D, hD, hDmod, -⟩ := Real.exists_subseq_tendsto_of_sqrt_modulus
    ‹I.OrdConnected› (fun n => I.domRestrict (f n))
    (fun t => (Metric.isBounded_Icc (0 : ℝ) 1).subset
      (range_subset_iff.2 fun n => hf01 n t.2)) le_rfl
    (fun n s t hst => by simpa using hf n s.2 t.2 hst)
  refine ⟨φ, hφ, fun t => if ht : t ∈ I then D ⟨t, ht⟩ else 0, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    simp only [dite_eq_left hs, dite_eq_left ht]
    simpa using hDmod ⟨s, hs⟩ ⟨t, ht⟩ hst
  · intro t ht
    simp only [dite_eq_left ht]
    exact isClosed_Icc.mem_of_tendsto (hD ⟨t, ht⟩)
      (Eventually.of_forall fun n => hf01 (φ n) ht)
  · intro t ht
    simp only [dite_eq_left ht]
    exact hD ⟨t, ht⟩

/-! ### Pointwise determination by `L¹` limits -/

section Determination

variable {ι : Type*} {l : Filter ι} {I : Set ℝ} {f : ι → ℝ → ℝ} {g : ℝ → ℝ}

/-- If `F i → 0` in `L¹(I)` and `A ⊆ I` has positive measure, then eventually `|F i|` is
below any positive level somewhere on `A`. -/
private lemma eventually_exists_abs_lt_of_tendsto_eLpNorm {F : ι → ℝ → ℝ}
    (hF : Tendsto (fun i => eLpNorm (F i) 1 (volume.restrict I)) l (𝓝 0))
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ I) (hA0 : volume A ≠ 0)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ i in l, ∃ u ∈ A, |F i u| < η := by
  have hpos : 0 < ENNReal.ofReal η * volume A :=
    pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.ofReal_pos.2 hη).ne' hA0)
  filter_upwards [(tendsto_order.1 hF).2 _ hpos] with i hi
  by_contra! h
  refine hi.not_ge ?_
  calc ENNReal.ofReal η * volume A
      = ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal η) x ∂(volume.restrict I) := by
        rw [lintegral_indicator_const hA, Measure.restrict_apply hA, inter_eq_left.2 hAI]
    _ ≤ ∫⁻ x, ‖F i x‖ₑ ∂(volume.restrict I) := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx, Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (h x hx)
        · simp [indicator_of_notMem hx]
    _ ≤ eLpNorm (F i) 1 (volume.restrict I) := lintegral_enorm_le_eLpNorm_one

/-- Upper half of pointwise convergence from `L¹` convergence. Let non-decreasing `f i → g`
in `L¹(I)`, let `t ∈ I` have a right neighbourhood in `I` and let `g` be right-continuous at `t`.
Then eventually `f i t < c` for every `c > g t`. This applies at the bottom of `I` but not at its
top. -/
theorem eventually_apply_lt_of_monotoneOn_of_tendsto_eLpNorm_one (hf : ∀ i, MonotoneOn (f i) I)
    (hfg : Tendsto (fun i => eLpNorm (f i - g) 1 (volume.restrict I)) l (𝓝 0))
    {t : ℝ} (ht : t ∈ I) (hI : I ∈ 𝓝[>] t) (hg : ContinuousWithinAt g (Ioi t) t)
    {c : ℝ} (hc : g t < c) : ∀ᶠ i in l, f i t < c := by
  have hgc : g ⁻¹' Iio ((g t + c) / 2) ∈ 𝓝[>] t := hg (Iio_mem_nhds (by linarith))
  obtain ⟨s, hts, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (inter_mem hI hgc)
  have hvol : volume (Ioo t s) ≠ 0 := by
    simpa [Real.volume_Ioo] using hts
  filter_upwards [eventually_exists_abs_lt_of_tendsto_eLpNorm hfg measurableSet_Ioo
    (fun u hu => (hs hu).1) hvol (η := (c - g t) / 2) (by linarith)] with i ⟨u, hu, hiu⟩
  have h1 : f i t ≤ f i u := hf i ht (hs hu).1 hu.1.le
  have h2 : g u < (g t + c) / 2 := (hs hu).2
  have h3 := (abs_lt.1 hiu).2
  simp only [Pi.sub_apply] at h3
  linarith

/-- Lower half of pointwise convergence from `L¹` convergence. Let non-decreasing `f i → g`
in `L¹(I)`, let `t ∈ I` have a left neighbourhood in `I` and let `g` be left-continuous at `t`.
Then eventually `c < f i t` for every `c < g t`. This applies at the top of `I` but not at its
bottom. -/
theorem eventually_lt_apply_of_monotoneOn_of_tendsto_eLpNorm_one (hf : ∀ i, MonotoneOn (f i) I)
    (hfg : Tendsto (fun i => eLpNorm (f i - g) 1 (volume.restrict I)) l (𝓝 0))
    {t : ℝ} (ht : t ∈ I) (hI : I ∈ 𝓝[<] t) (hg : ContinuousWithinAt g (Iio t) t)
    {c : ℝ} (hc : c < g t) : ∀ᶠ i in l, c < f i t := by
  have hgc : g ⁻¹' Ioi ((c + g t) / 2) ∈ 𝓝[<] t := hg (Ioi_mem_nhds (by linarith))
  obtain ⟨s, hst, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (inter_mem hI hgc)
  have hvol : volume (Ioo s t) ≠ 0 := by
    simpa [Real.volume_Ioo] using hst
  filter_upwards [eventually_exists_abs_lt_of_tendsto_eLpNorm hfg measurableSet_Ioo
    (fun u hu => (hs hu).1) hvol (η := (g t - c) / 2) (by linarith)] with i ⟨u, hu, hiu⟩
  have h1 : f i u ≤ f i t := hf i (hs hu).1 ht hu.2.le
  have h2 : (c + g t) / 2 < g u := (hs hu).2
  have h3 := (abs_lt.1 hiu).1
  simp only [Pi.sub_apply] at h3
  linarith

/-- **Pointwise determination by `L¹` limits.** If non-decreasing functions `f i` converge to
`g` in `L¹(I)` along any filter, then `f i t → g t` at every interior point `t` of `I` at which
`g` is continuous. Neither boundedness nor monotonicity of `g` is needed. Interior points cannot
be replaced by arbitrary points of `I`: changing a monotone function at an endpoint of `I` keeps
it monotone and does not change its `L¹` class, so there only one of the two one-sided bounds
survives. -/
theorem tendsto_apply_of_monotoneOn_of_tendsto_eLpNorm_one (hf : ∀ i, MonotoneOn (f i) I)
    (hfg : Tendsto (fun i => eLpNorm (f i - g) 1 (volume.restrict I)) l (𝓝 0))
    {t : ℝ} (ht : t ∈ interior I) (hg : ContinuousAt g t) :
    Tendsto (fun i => f i t) l (𝓝 (g t)) := by
  have hI : I ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 ht
  exact tendsto_order.2
    ⟨fun c hc => eventually_lt_apply_of_monotoneOn_of_tendsto_eLpNorm_one hf hfg
      (interior_subset ht) (mem_nhdsWithin_of_mem_nhds hI) hg.continuousWithinAt hc,
    fun c hc => eventually_apply_lt_of_monotoneOn_of_tendsto_eLpNorm_one hf hfg
      (interior_subset ht) (mem_nhdsWithin_of_mem_nhds hI) hg.continuousWithinAt hc⟩

/-- An interval in `ℝ` has at most two points outside its interior. -/
private lemma countable_diff_interior [I.OrdConnected] : (I \ interior I).Countable := by
  have hsub : I \ interior I ⊆ (I ∩ lowerBounds I) ∪ (I ∩ upperBounds I) := by
    rintro t ⟨ht, hti⟩
    by_contra! h
    simp only [mem_union, mem_inter_iff, ht, true_and, not_or, mem_lowerBounds,
      mem_upperBounds, not_forall, not_le, exists_prop] at h
    obtain ⟨⟨a, ha, hat⟩, ⟨b, hb, htb⟩⟩ := h
    exact hti (mem_interior_iff_mem_nhds.2 (mem_of_superset (Ioo_mem_nhds hat htb)
      (Ioo_subset_Icc_self.trans (Set.OrdConnected.out ‹_› ha hb))))
  refine (Set.Countable.union ?_ ?_).mono hsub
  · exact Set.Subsingleton.countable fun x hx y hy => le_antisymm (hx.2 hy.1) (hy.2 hx.1)
  · exact Set.Subsingleton.countable fun x hx y hy => le_antisymm (hy.2 hx.1) (hx.2 hy.1)

/-- **Determination off a countable set.** For a non-decreasing `g` on `I` there is one countable
set `Q`, depending only on `g` and `I` (the discontinuities of `g` together with the endpoints of
`I`), such that `g` is continuous at every `t ∈ I \ Q`, and every family of non-decreasing `f i`
converging to `g` in `L¹(I)` along any filter has `f i t → g t` at every `t ∈ I \ Q`. -/
theorem MonotoneOn.exists_countable_tendsto_apply_of_tendsto_eLpNorm_one [I.OrdConnected]
    (hg : MonotoneOn g I) :
    ∃ Q : Set ℝ, Q.Countable ∧ (∀ t ∈ I \ Q, ContinuousAt g t) ∧
      ∀ {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ}, (∀ i, MonotoneOn (f i) I) →
        Tendsto (fun i => eLpNorm (f i - g) 1 (volume.restrict I)) l (𝓝 0) →
        ∀ t ∈ I \ Q, Tendsto (fun i => f i t) l (𝓝 (g t)) := by
  have key : ∀ t ∈ I \ ({t ∈ I | ¬ContinuousWithinAt g I t} ∪ (I \ interior I)),
      t ∈ interior I ∧ ContinuousAt g t := by
    rintro t ⟨htI, htQ⟩
    have hint : t ∈ interior I := by
      by_contra h
      exact htQ (Or.inr ⟨htI, h⟩)
    have hcont : ContinuousWithinAt g I t := by
      by_contra h
      exact htQ (Or.inl ⟨htI, h⟩)
    exact ⟨hint, hcont.continuousAt (mem_interior_iff_mem_nhds.1 hint)⟩
  exact ⟨_, hg.countable_not_continuousWithinAt.union countable_diff_interior,
    fun t ht => (key t ht).2, fun hF hFg t ht =>
      tendsto_apply_of_monotoneOn_of_tendsto_eLpNorm_one hF hFg (key t ht).1 (key t ht).2⟩

/-- **Uniqueness of the value at continuity points.** If a non-decreasing `f` agrees almost
everywhere on `I` with `g`, and `g` is continuous at an interior point `t` of `I`, then
`f t = g t`. -/
theorem MonotoneOn.eq_of_ae_eq_of_continuousAt {f : ℝ → ℝ} (hf : MonotoneOn f I)
    (hfg : f =ᵐ[volume.restrict I] g) {t : ℝ} (ht : t ∈ interior I) (hg : ContinuousAt g t) :
    f t = g t := by
  have h0 : eLpNorm (f - g) 1 (volume.restrict I) = 0 := by
    rw [eLpNorm_congr_ae (hfg.mono fun x hx => by simp [hx] : f - g =ᵐ[volume.restrict I] 0)]
    exact eLpNorm_zero
  exact tendsto_nhds_unique tendsto_const_nhds
    (tendsto_apply_of_monotoneOn_of_tendsto_eLpNorm_one (l := (atTop : Filter ℕ))
      (f := fun _ => f) (fun _ => hf) (by simp [h0]) ht hg)

end Determination

/-! ### `L¹` compactness -/

section Compactness

variable {I : Set ℝ} {g : ℝ → ℝ}

/-- Pointwise convergence on a bounded interval of non-decreasing `[0, 1]`-valued functions
implies convergence in `L¹(I)`, by dominated convergence. -/
theorem tendsto_eLpNorm_one_of_tendsto_of_monotoneOn [I.OrdConnected]
    (hI : Bornology.IsBounded I) {f : ℕ → ℝ → ℝ} (hf : ∀ n, MonotoneOn (f n) I)
    (hf01 : ∀ n, MapsTo (f n) I (Icc 0 1))
    (hlim : ∀ t ∈ I, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => eLpNorm (f n - g) 1 (volume.restrict I)) atTop (𝓝 0) := by
  have hIm : MeasurableSet I := Set.OrdConnected.measurableSet ‹_›
  have : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.2 hI.measure_lt_top.ne
  have hmeas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict I) := fun n =>
    (aemeasurable_restrict_of_monotoneOn hIm (hf n)).aestronglyMeasurable
  have hlim' : ∀ᵐ t ∂(volume.restrict I), Tendsto (fun n => f n t) atTop (𝓝 (g t)) :=
    ae_restrict_of_forall_mem hIm hlim
  have hg : AEStronglyMeasurable g (volume.restrict I) :=
    aestronglyMeasurable_of_tendsto_ae _ hmeas hlim'
  have hbound : ∀ n, ∀ᵐ t ∂(volume.restrict I), ‖f n t‖ ≤ (fun _ => (1 : ℝ)) t := fun n =>
    ae_restrict_of_forall_mem hIm fun t ht => by
      have h := hf01 n ht
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h.1], h.2⟩
  refine (tendsto_lintegral_norm_of_dominated_convergence hmeas (hasFiniteIntegral_const 1)
    hbound hlim').congr fun n => ?_
  rw [eLpNorm_one_eq_lintegral_enorm ((hmeas n).sub hg)]
  simp [Real.enorm_eq_ofReal_abs]

/-- **`L¹` compactness of monotone functions.** On a bounded interval `I ⊆ ℝ`, the classes in
`L¹(I)` represented by non-decreasing `[0, 1]`-valued functions form a compact set. -/
theorem isCompact_setOf_ae_eq_monotoneOn [I.OrdConnected] (hI : Bornology.IsBounded I) :
    IsCompact {F : Lp ℝ 1 (volume.restrict I) |
      ∃ f : ℝ → ℝ, MonotoneOn f I ∧ MapsTo f I (Icc 0 1) ∧
        (F : ℝ → ℝ) =ᵐ[volume.restrict I] f} := by
  refine IsSeqCompact.isCompact fun F hF => ?_
  choose f hfm hf01 hFf using hF
  obtain ⟨φ, hφ, g, hgm, hg01, hlim⟩ := exists_subseq_tendsto_of_monotoneOn hfm hf01
  have hIm : MeasurableSet I := Set.OrdConnected.measurableSet ‹_›
  have : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.2 hI.measure_lt_top.ne
  have hgmem : MemLp g 1 (volume.restrict I) :=
    MemLp.of_bound (aemeasurable_restrict_of_monotoneOn hIm hgm).aestronglyMeasurable 1
      (ae_restrict_of_forall_mem hIm fun t ht => by
        have h := hg01 ht
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [h.1], h.2⟩)
  refine ⟨hgmem.toLp g, ⟨g, hgm, hg01, hgmem.coeFn_toLp⟩, φ, hφ, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_one_of_tendsto_of_monotoneOn hI (fun n => hfm (φ n))
    (fun n => hf01 (φ n)) hlim).congr fun n => ?_
  exact eLpNorm_congr_ae ((hFf (φ n)).sub hgmem.coeFn_toLp).symm

end Compactness

/-! ### The right-limit representative and further subsequences -/

open Function

section RightLimWithinReal

variable {I : Set ℝ} [I.OrdConnected] {g : ℝ → ℝ}

/-- The right limit within `I` of a function monotone on `I` differs from it only on a countable
subset of `I`, hence almost everywhere for every measure without atoms. -/
theorem MonotoneOn.rightLimWithin_ae_eq {μ : Measure ℝ} [NullSingletonClass μ]
    (hg : MonotoneOn g I) : rightLimWithin g I =ᵐ[μ] g := by
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (hg.countable_not_continuousWithinAt.measure_zero μ)
  intro t ht
  have htI : t ∈ I := by
    by_contra h
    exact ht (rightLimWithin_of_notMem h)
  exact ⟨htI, fun hc =>
    ht (rightLimWithin_eq_of_continuousWithinAt htI (hc.mono inter_subset_left))⟩

/-- **The right-continuous representative.** For a non-decreasing `g` on `I` there is one
countable set `Q`, depending only on `g` and `I`, such that the right-continuous representative
`rightLimWithin g I` is continuous at every `t ∈ I \ Q`, and every family of non-decreasing `f i`
converging to `g` in `L¹(I)` along any filter converges in `L¹(I)` to `rightLimWithin g I` and
has `f i t → rightLimWithin g I t` at every `t ∈ I \ Q`. -/
theorem MonotoneOn.exists_countable_tendsto_rightLimWithin_of_tendsto_eLpNorm_one
    (hg : MonotoneOn g I) :
    ∃ Q : Set ℝ, Q.Countable ∧ (∀ t ∈ I \ Q, ContinuousAt (rightLimWithin g I) t) ∧
      ∀ {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ}, (∀ i, MonotoneOn (f i) I) →
        Tendsto (fun i => eLpNorm (f i - g) 1 (volume.restrict I)) l (𝓝 0) →
        Tendsto (fun i => eLpNorm (f i - rightLimWithin g I) 1 (volume.restrict I)) l (𝓝 0) ∧
          ∀ t ∈ I \ Q, Tendsto (fun i => f i t) l (𝓝 (rightLimWithin g I t)) := by
  obtain ⟨Q, hQ, hQc, hQt⟩ :=
    hg.rightLimWithin.exists_countable_tendsto_apply_of_tendsto_eLpNorm_one
  refine ⟨Q, hQ, hQc, fun hf hfg => ?_⟩
  have h := hfg.congr fun i =>
    eLpNorm_congr_ae (EventuallyEq.rfl.sub hg.rightLimWithin_ae_eq.symm)
  exact ⟨h, hQt hf h⟩

/-- **A further subsequence converging everywhere.** If non-decreasing `[0, 1]`-valued `f n`
converge in `L¹(I)` to a non-decreasing `g`, then a subsequence converges at every point of `I`
to a non-decreasing `[0, 1]`-valued `g'` which agrees with `g` almost everywhere on `I`, and
everywhere on `I` off a countable set. No boundedness of `I` is needed. This is the remark's
last claim, the analogue of Theorem 7.7. -/
theorem MonotoneOn.exists_subseq_tendsto_of_tendsto_eLpNorm_one (hg : MonotoneOn g I)
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, MonotoneOn (f n) I) (hf01 : ∀ n, MapsTo (f n) I (Icc 0 1))
    (hfg : Tendsto (fun n => eLpNorm (f n - g) 1 (volume.restrict I)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g' : ℝ → ℝ, MonotoneOn g' I ∧ MapsTo g' I (Icc 0 1) ∧
      (∀ t ∈ I, Tendsto (fun n => f (φ n) t) atTop (𝓝 (g' t))) ∧
      g' =ᵐ[volume.restrict I] g ∧
      ∃ Q : Set ℝ, Q.Countable ∧ ∀ t ∈ I \ Q, g' t = g t := by
  obtain ⟨φ, hφ, g', hg'm, hg'01, hlim⟩ := exists_subseq_tendsto_of_monotoneOn hf hf01
  obtain ⟨Q, hQ, -, hQt⟩ := hg.exists_countable_tendsto_apply_of_tendsto_eLpNorm_one
  have heq : ∀ t ∈ I \ Q, g' t = g t := fun t ht =>
    tendsto_nhds_unique (hlim t ht.1)
      (hQt (fun n => hf (φ n)) (hfg.comp hφ.tendsto_atTop) t ht)
  refine ⟨φ, hφ, g', hg'm, hg'01, hlim, ?_, Q, hQ, heq⟩
  rw [EventuallyEq, ae_restrict_iff' (Set.OrdConnected.measurableSet ‹_›), ae_iff]
  refine measure_mono_null ?_ (hQ.measure_zero volume)
  intro t ht
  simp only [not_imp] at ht
  by_contra hq
  exact ht.2 (heq t ⟨ht.1, hq⟩)

/-- **The monotone-function analogy, assembled.** Every sequence of non-decreasing functions
from a bounded interval `I` to `[0, 1]` has a subsequence and a non-decreasing `[0, 1]`-valued
`g` such that: the subsequence converges to `g` at every point of `I` and in `L¹(I)`; the
right-continuous representative `rightLimWithin g I` agrees with `g` almost everywhere and is
right-continuous within `I`; and off a countable set `Q` it is continuous and equal to `g`. -/
theorem exists_subseq_tendsto_of_monotoneOn_of_isBounded (hI : Bornology.IsBounded I)
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, MonotoneOn (f n) I) (hf01 : ∀ n, MapsTo (f n) I (Icc 0 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → ℝ, MonotoneOn g I ∧ MapsTo g I (Icc 0 1) ∧
      (∀ t ∈ I, Tendsto (fun n => f (φ n) t) atTop (𝓝 (g t))) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) 1 (volume.restrict I)) atTop (𝓝 0) ∧
      rightLimWithin g I =ᵐ[volume.restrict I] g ∧
      (∀ t ∈ I, ContinuousWithinAt (rightLimWithin g I) (I ∩ Ici t) t) ∧
      ∃ Q : Set ℝ, Q.Countable ∧ ∀ t ∈ I \ Q,
        ContinuousAt (rightLimWithin g I) t ∧ rightLimWithin g I t = g t := by
  obtain ⟨φ, hφ, g, hgm, hg01, hlim⟩ := exists_subseq_tendsto_of_monotoneOn hf hf01
  have hL1 := tendsto_eLpNorm_one_of_tendsto_of_monotoneOn hI (fun n => hf (φ n))
    (fun n => hf01 (φ n)) hlim
  obtain ⟨Q, hQ, hQc, hQt⟩ := hgm.exists_countable_tendsto_rightLimWithin_of_tendsto_eLpNorm_one
  refine ⟨φ, hφ, g, hgm, hg01, hlim, hL1, hgm.rightLimWithin_ae_eq,
    fun t ht => hgm.continuousWithinAt_rightLimWithin ht, Q, hQ, fun t ht => ⟨hQc t ht, ?_⟩⟩
  exact tendsto_nhds_unique ((hQt (fun n => hf (φ n)) hL1).2 t ht) (hlim t ht.1)

end RightLimWithinReal
