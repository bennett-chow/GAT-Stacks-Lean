/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairVaryingIncreasingLimit
import RicciFlow.Bamler.MetricFlow.PairWindowedCauchyLimit
/-!
# Windowed prefix extensions over varying intervals (W-5, checkpoint A)

Journal Theorem 7.7 over varying intervals (Inventiones 2023, p. 1225; standing assumptions
p. 1224; arXiv label `Thm_compactness_CF_conv_timewise`, l. 4252-4262 of the pinned TeX,
uniformity construction l. 4640-4674), windowed route, step W-5: the accuracy input for ONE
correspondence that is uniform on every compact continuity set of the limit mean.

P-E's fixed-interval construction (`PairTimewiseLimitFixed`) extends, for each index, ONE old
binary correspondence on the first `N` samples of ONE sampler over the whole hull of those
samples and then over the whole fixed interval. Over varying intervals with an unbounded past or
a non-attained top, the `n`-th original pair lives only on `I n`, so its extension is taken over
a WINDOW `U ⊆ I n ∩ I^∞`:

* `IsWindowedPrefixExtension`: ONE exact near-minimal extension, over a window, of a
  correspondence of the `n`-th ORIGINAL flow and the limit flow on the first `N` samples of ONE
  sampler of the limit interval. The near-minimality is stated for the REAL value of the least
  forward sample, so that it survives restriction to every sub-window without dependent
  rewriting. `exists_isWindowedPrefixExtension` builds it from main's
  `exists_exact_near_minimal_extension`, with P-E's selector `leastSample`;
* `capSampler`: on a window `[a, d]` whose top is a sample, every sample outside the window is
  replaced by `d`. The capped sampler satisfies P-E's sampler hypotheses exactly
  (`capSampler_right_dense`, `capSampler_disc`) and its prefix is the window part of the
  original prefix (`samplePrefix_capSampler`);
* `lowerVarying`: a correspondence of the original flows over a window, read as a binary
  correspondence of the restricted pairs (the inverse reading of `liftRestrictedVarying`);
* `IsWindowedPrefixExtension.isPrefixExtension_lower`: restricted to `[a, d]` and lowered, a
  windowed prefix extension is EXACTLY P-E's `IsPrefixExtension` for the capped sampler;
* `exists_window_compactnessBounds_with_limit`: ONE controlled class `(V', b')` on `[a, d]`,
  with `b'` chosen before the data, for the restricted originals (eventually) and the limit;
* `eventually_fDistanceWithin_le_of_isWindowedPrefixExtension`: the windowed accuracy step. It
  applies P-E's `eventually_fDistanceWithin_le_of_isPrefixExtension` UNCHANGED on the fixed
  window `[a, d]`, where `d ≥ c` is a sample, to the restrictions of the same windowed
  extensions. Since the windowed extensions are fixed before the test set, uniformity over
  EVERY compact continuity set is inherited.

Every compact test window has a fixed bottom (bounded depth) and an attained top `d`, which is
eventually a prefix sample; the forward selector of every window time then stays in the window.
P-E's three-branch step handles the top `d` through the window class, whether or not `d` is the
top of `I^∞`.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u

section CapSampler
variable {L I' : Set ℝ}

/-- The sampler of a sub-window `I'`, obtained from a sampler `T` of `L` by replacing every
sample outside `I'` by one fixed time `c` of `I'`. -/
noncomputable def capSampler (T : ℕ → L) (c : I') : ℕ → I' := fun j =>
  open Classical in if h : (T j : ℝ) ∈ I' then ⟨T j, h⟩ else c

/-- A sample inside the window is kept. -/
theorem capSampler_of_mem (T : ℕ → L) (c : I') {j : ℕ} (h : (T j : ℝ) ∈ I') :
    (capSampler T c j : ℝ) = T j := by
  simp only [capSampler, h, ↓reduceDIte]

/-- A sample outside the window is replaced by the fixed time. -/
theorem capSampler_of_notMem (T : ℕ → L) (c : I') {j : ℕ} (h : (T j : ℝ) ∉ I') :
    (capSampler T c j : ℝ) = c := by
  simp only [capSampler, h, ↓reduceDIte]

/-- On a window `[a, d]` of the sampler's interval, the sampler capped at the top `d` is
right-dense at every window time, as P-E's sampler hypothesis requires. -/
theorem capSampler_right_dense {T : ℕ → L}
    (hright : ∀ t : L, ∀ ε > 0, ∃ j, t ≤ T j ∧ (T j : ℝ) < t + ε) {a d : ℝ}
    (hW : Icc a d ⊆ L) (had : a ≤ d) :
    ∀ t : Icc a d, ∀ ε > 0, ∃ j, t ≤ capSampler T (⟨d, had, le_rfl⟩ : Icc a d) j ∧
      (capSampler T (⟨d, had, le_rfl⟩ : Icc a d) j : ℝ) < t + ε := by
  intro t ε hε
  rcases eq_or_lt_of_le t.2.2 with htd | htd
  · obtain ⟨j, hj1, hj2⟩ := hright ⟨t, hW t.2⟩ ε hε
    have hj1' : (t : ℝ) ≤ T j := hj1
    refine ⟨j, ?_, ?_⟩
    · by_cases h : (T j : ℝ) ∈ Icc a d
      · change (t : ℝ) ≤ capSampler T _ j
        rw [capSampler_of_mem T _ h]
        exact hj1'
      · change (t : ℝ) ≤ capSampler T _ j
        rw [capSampler_of_notMem T _ h]
        exact htd.le
    · by_cases h : (T j : ℝ) ∈ Icc a d
      · rw [capSampler_of_mem T _ h]
        exact hj2
      · rw [capSampler_of_notMem T _ h]
        change d < (t : ℝ) + ε
        linarith
  · obtain ⟨j, hj1, hj2⟩ := hright ⟨t, hW t.2⟩ (min ε (d - t)) (lt_min hε (by linarith))
    have hj1' : (t : ℝ) ≤ T j := hj1
    have hmem : (T j : ℝ) ∈ Icc a d :=
      ⟨t.2.1.trans hj1', by linarith [min_le_right ε (d - t)]⟩
    refine ⟨j, ?_, ?_⟩
    · change (t : ℝ) ≤ capSampler T _ j
      rw [capSampler_of_mem T _ hmem]
      exact hj1'
    · rw [capSampler_of_mem T _ hmem]
      linarith [min_le_left ε (d - t)]

/-- Every discontinuity, inside the window, of the restriction of `D` is a discontinuity of
`D`, hence a sample, hence a value of the capped sampler. -/
theorem capSampler_disc {T : ℕ → L} {D : L → ℝ}
    (hdisc : ∀ t : L, ¬ ContinuousAt D t → t ∈ range T) (hW : I' ⊆ L) (c : I') :
    ∀ t : I', ¬ ContinuousAt (fun s : I' => D ⟨s, hW s.2⟩) t → t ∈ range (capSampler T c) := by
  intro t ht
  have hD : ¬ ContinuousAt D ⟨t, hW t.2⟩ := fun hc =>
    ht (ContinuousAt.comp (f := Set.inclusion hW) hc (continuous_inclusion hW).continuousAt)
  obtain ⟨j, hj⟩ := hdisc _ hD
  have hmem : (T j : ℝ) ∈ I' := by
    rw [hj]
    exact t.2
  exact ⟨j, Subtype.ext ((capSampler_of_mem T c hmem).trans (congrArg Subtype.val hj))⟩

/-- Once the fixed time is a prefix sample, the prefix of the capped sampler is exactly the
window part of the original prefix. -/
theorem samplePrefix_capSampler (T : ℕ → L) (c : I') {N : ℕ}
    (hc : (c : ℝ) ∈ samplePrefix T N) :
    samplePrefix (capSampler T c) N = samplePrefix T N ∩ I' := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := mem_samplePrefix.mp hx
    by_cases h : (T j : ℝ) ∈ I'
    · rw [capSampler_of_mem T c h]
      exact ⟨mem_samplePrefix.mpr ⟨j, hj, rfl⟩, h⟩
    · rw [capSampler_of_notMem T c h]
      exact ⟨hc, c.2⟩
  · rintro ⟨hx, h⟩
    obtain ⟨j, hj, rfl⟩ := mem_samplePrefix.mp hx
    exact mem_samplePrefix.mpr ⟨j, hj, capSampler_of_mem T c h⟩

end CapSampler

section Lower
variable {I : ℕ → Set ℝ} {L W : Set ℝ}

/-- A correspondence of the `n`-th original flow and the limit flow over a window, read as a
binary correspondence of the two restricted pairs over that window, with the same fibers and
maps. This is the inverse reading of `liftRestrictedVarying`; main's private
`toRestrictedBinary` (`PairConvergenceUniqueness`) is the same reading for a correspondence of
the whole family. -/
def lowerVarying (P : ∀ n, MetricFlowPair.{u} (I n)) (Q : MetricFlowPair.{u} L) (n : ℕ)
    (h₁ : W ⊆ I n) (h₂ : W ⊆ L)
    (E : Correspondence.{u, u} (fun b => (varyingFamily P Q (starIndex n b)).flow) W) :
    BinaryCorrespondence.{u, u} ((P n).restrict h₁) (Q.restrict h₂) where
  Space := E.Space
  metric := E.metric
  times := E.times
  subset_domain b := by
    cases b
    · exact fun t ht => ⟨E.subset_ambient false ht, E.subset_domain false ht⟩
    · exact fun t ht => ⟨E.subset_ambient true ht, E.subset_domain true ht⟩
  subset_ambient := E.subset_ambient
  embedding b := by cases b <;> exact E.embedding _
  isometry_embedding b := by cases b <;> exact E.isometry_embedding _

/-- A comparison of the lowered correspondence is the same comparison of the original one. -/
def lowerVaryingComparison (P : ∀ n, MetricFlowPair.{u} (I n)) (Q : MetricFlowPair.{u} L)
    (n : ℕ) (h₁ : W ⊆ I n) (h₂ : W ⊆ L)
    (E : Correspondence.{u, u} (fun b => (varyingFamily P Q (starIndex n b)).flow) W)
    {J : Set ℝ} {r : ℝ}
    (B : (lowerVarying P Q n h₁ h₂ E).AdmissibleComparison false true
      ((P n).restrict h₁).conjugate (Q.restrict h₂).conjugate J r) :
    E.AdmissibleComparison false true (P n).conjugate Q.conjugate J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩

/-- Lowering does not decrease the within-distance of the original correspondence. -/
theorem fDistanceWithin_le_lowerVarying (P : ∀ n, MetricFlowPair.{u} (I n))
    (Q : MetricFlowPair.{u} L) (n : ℕ) (h₁ : W ⊆ I n) (h₂ : W ⊆ L)
    (E : Correspondence.{u, u} (fun b => (varyingFamily P Q (starIndex n b)).flow) W)
    (J : Set ℝ) :
    E.fDistanceWithin false true (P n).conjugate Q.conjugate J ≤
      (lowerVarying P Q n h₁ h₂ E).fDistanceWithin false true ((P n).restrict h₁).conjugate
        (Q.restrict h₂).conjugate J :=
  le_fDistanceWithin fun _ B =>
    MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
      (lowerVaryingComparison P Q n h₁ h₂ E B)

end Lower

section Extension

/-- **Windowed prefix extension.** `E` is ONE exact near-minimal extension, over a window `U`,
of a correspondence of the `n`-th ORIGINAL flow and the limit flow on the first `N` samples of
ONE sampler `T` of the limit ambient `L`: the samples lie in the window; the window consists of
common original and limit times, each at or below a sample; `E` is fully defined on `U`; for
every new window time `t`, with least sample `s ≥ t` (stated for the REAL value `s`, through its
minimality), one isometry of the old fiber at `s` into the new fiber at `t` makes both actual
canonical cross costs near-minimal against EVERY competitor, with error `√(s - t)`; and the old
correspondence `E` restricted to the samples has an actual comparison retaining them, of radius
below `a`.

Source: the windowed analogue of P-E's `IsPrefixExtension` (`PairTimewiseLimitFixed`). Exactly
what changed: the flows are the ORIGINAL flows of the `n`-th pair and the limit, indexed by
`starIndex n`, instead of a binary family of two pairs over one ambient; the extension lives on
a window `U` instead of on `sampleHull T N` followed by an ambient extension; the old
correspondence is the restriction of `E` to the samples; and the near-minimality is quantified
over the real value of the least forward sample instead of the subtype `leastSample T N`. -/
def IsWindowedPrefixExtension {I : ℕ → Set ℝ} {L : Set ℝ} (P : ∀ n, MetricFlowPair.{u} (I n))
    (Q : MetricFlowPair.{u} L) (n : ℕ) (T : ℕ → L) (N : ℕ) (U : Set ℝ) (a : ℝ)
    (E : Correspondence.{u, u} (fun b => (varyingFamily P Q (starIndex n b)).flow) U) : Prop :=
  ∃ (hSU : samplePrefix T N ⊆ U) (hU : ∀ b, U ⊆ (varyingFamily P Q (starIndex n b)).times)
    (hE : E.IsFullyDefinedOn U),
    (∀ t ∈ U, ∃ j < N, t ≤ (T j : ℝ)) ∧
    (∀ (t s : ℝ) (ht : t ∈ U) (hs : s ∈ samplePrefix T N) (hts : t ≤ s),
      t ∉ samplePrefix T N → (∀ s' ∈ samplePrefix T N, t ≤ s' → s ≤ s') →
      ∃ e : E.Space ⟨s, hSU hs⟩ → E.Space ⟨t, ht⟩, Isometry e ∧ ∀ b : Bool,
        ∀ f : Metric.CommonEmbedding
            ((varyingFamily P Q (starIndex n b)).flow.Slice ⟨t, hU b ht⟩)
            ((varyingFamily P Q (starIndex n b)).flow.Slice ⟨s, hU b (hSU hs)⟩),
          (∫⁻ y, ∫⁻ x, edist (E.embedding b ⟨t, hE b ht⟩ x)
              (e (E.embedding b ⟨s, hE b (hSU hs)⟩ y))
            ∂(varyingFamily P Q (starIndex n b)).flow.kernel ⟨t, hU b ht⟩
              ⟨s, hU b (hSU hs)⟩ hts y
            ∂((varyingFamily P Q (starIndex n b)).conjugate.probability
              ⟨s, hU b (hSU hs)⟩ : Measure _)) ≤
          (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
            ∂(varyingFamily P Q (starIndex n b)).flow.kernel ⟨t, hU b ht⟩
              ⟨s, hU b (hSU hs)⟩ hts y
            ∂((varyingFamily P Q (starIndex n b)).conjugate.probability
              ⟨s, hU b (hSU hs)⟩ : Measure _)) +
            ENNReal.ofReal (Real.sqrt (s - t))) ∧
    ∃ ρ : ℝ, ρ < a ∧ Nonempty ((E.restrictTime hSU).AdmissibleComparison false true
      (P n).conjugate Q.conjugate (samplePrefix T N) ρ)

/-- **Existence of windowed prefix extensions.** Every correspondence of the `n`-th original
flow and the limit flow on the first `N` samples, with an actual comparison retaining them of
radius `ρ < a`, is the restriction of ONE windowed prefix extension over every window of common
original and limit times which contains the samples and lies at or below them.

Source: the windowed analogue of P-E's `exists_isPrefixExtension`. The extension is main's
`exists_exact_near_minimal_extension` for P-E's least forward sample selector `leastSample`; no
ambient extension is needed, and the near-minimality is read for the real value of the least
sample. -/
theorem exists_isWindowedPrefixExtension {I : ℕ → Set ℝ} {L : Set ℝ}
    (P : ∀ n, MetricFlowPair.{u} (I n)) (Q : MetricFlowPair.{u} L) (n : ℕ) (T : ℕ → L)
    (N : ℕ) {U : Set ℝ} (hSU : samplePrefix T N ⊆ U) (hUP : U ⊆ (P n).times)
    (hUQ : U ⊆ Q.times) (hUS : ∀ t ∈ U, ∃ j < N, t ≤ (T j : ℝ)) {a ρ : ℝ} (hρ : ρ < a)
    (C : Correspondence.{u, u} (fun b => (varyingFamily P Q (starIndex n b)).flow)
      (samplePrefix T N))
    (D : C.AdmissibleComparison false true (P n).conjugate Q.conjugate (samplePrefix T N) ρ) :
    ∃ E : Correspondence.{u, u} (fun b => (varyingFamily P Q (starIndex n b)).flow) U,
      IsWindowedPrefixExtension P Q n T N U a E := by
  have hA : ∀ b, U ⊆ (varyingFamily P Q (starIndex n b)).times := fun b => by
    cases b
    exacts [hUP, hUQ]
  have hC : C.IsFullyDefinedOn (samplePrefix T N) := fun b => by
    cases b
    exacts [fun t ht => (D.subset_commonTimes ht).1, fun t ht => (D.subset_commonTimes ht).2]
  have hhull (t : ℝ) (ht : t ∈ U) : t ∈ sampleHull T N := ⟨Q.subset (hUQ ht), hUS t ht⟩
  let τ : (U \ samplePrefix T N : Set ℝ) → samplePrefix T N := fun t =>
    leastSample T N ⟨t, hhull t t.2.1⟩
  have hτ (t : (U \ samplePrefix T N : Set ℝ)) : (t : ℝ) < τ t :=
    lt_leastSample T N ⟨t, hhull t t.2.1⟩ t.2.2
  obtain ⟨E, hE, hold, hm⟩ := C.exists_exact_near_minimal_extension
    (fun b => (varyingFamily P Q (starIndex n b)).conjugate) hSU hA hC τ hτ
  subst hold
  refine ⟨E, hSU, hA, hE, hUS, ?_, ρ, hρ, ⟨D⟩⟩
  intro t s ht hs hts htS hmin
  have hsτ : s = (τ ⟨t, ht, htS⟩ : ℝ) :=
    le_antisymm (hmin _ (τ ⟨t, ht, htS⟩).2 (le_leastSample T N ⟨t, hhull t ht⟩))
      (leastSample_le T N _ hs hts)
  subst hsτ
  obtain ⟨e, he, hineq⟩ := hm ⟨t, ht, htS⟩
  exact ⟨e, he, hineq⟩

/-- **A windowed prefix extension restricts to P-E's prefix extension.** Let `[a, d]` be a
window of `U` whose top `d = T j₀` is one of the first `N` samples. Then the windowed prefix
extension, restricted to `[a, d]` and lowered to the restricted pairs, is EXACTLY a prefix
extension in the sense of P-E's `IsPrefixExtension`, for the sampler capped at `d`, with the
same `N` and the same radius bound. -/
theorem IsWindowedPrefixExtension.isPrefixExtension_lower {I : ℕ → Set ℝ} {L : Set ℝ}
    {P : ∀ n, MetricFlowPair.{u} (I n)} {Q : MetricFlowPair.{u} L} {n : ℕ} {T : ℕ → L} {N : ℕ}
    {U : Set ℝ} {α : ℝ}
    {E : Correspondence.{u, u} (fun b => (varyingFamily P Q (starIndex n b)).flow) U}
    (hE : IsWindowedPrefixExtension P Q n T N U α E) {a : ℝ} {j₀ : ℕ} (hj₀ : j₀ < N)
    (haj : a ≤ T j₀) (hWU : Icc a (T j₀ : ℝ) ⊆ U) (h₁ : Icc a (T j₀ : ℝ) ⊆ I n)
    (h₂ : Icc a (T j₀ : ℝ) ⊆ L) {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hP' : ((P n).restrict h₁).CompactnessBounds (Icc a (T j₀ : ℝ)) H V b r)
    (hQ' : (Q.restrict h₂).CompactnessBounds (Icc a (T j₀ : ℝ)) H V b r) :
    IsPrefixExtension hP' hQ' (capSampler T (⟨T j₀, haj, le_rfl⟩ : Icc a (T j₀ : ℝ))) N α
      (lowerVarying P Q n h₁ h₂ (E.restrictTime hWU)) := by
  obtain ⟨hSU, hU, hEf, -, hnear, ρ, hρ, ⟨D₀⟩⟩ := hE
  have hc : ((⟨T j₀, haj, le_rfl⟩ : Icc a (T j₀ : ℝ)) : ℝ) ∈ samplePrefix T N := ⟨j₀, hj₀, rfl⟩
  have hpre := samplePrefix_capSampler T (⟨T j₀, haj, le_rfl⟩ : Icc a (T j₀ : ℝ)) hc
  have hpre' (x : ℝ) := Set.ext_iff.mp hpre x
  have hcW : (T j₀ : ℝ) ∈ samplePrefix (capSampler T
      (⟨T j₀, haj, le_rfl⟩ : Icc a (T j₀ : ℝ))) N := (hpre' _).mpr ⟨hc, haj, le_rfl⟩
  have hfullW (i : Bool) {t : ℝ} (ht : t ∈ Icc a (T j₀ : ℝ)) :
      t ∈ (lowerVarying P Q n h₁ h₂ (E.restrictTime hWU)).times i := ⟨hEf i (hWU ht), ht⟩
  refine ⟨((lowerVarying P Q n h₁ h₂ (E.restrictTime hWU)).restrictTime
      (sampleHull_subset _ N)).restrictTime (samplePrefix_subset_sampleHull _ N),
    fun i t ht => ⟨⟨hfullW i (samplePrefix_subset _ N ht),
      samplePrefix_subset_sampleHull _ N ht⟩, ht⟩,
    (lowerVarying P Q n h₁ h₂ (E.restrictTime hWU)).restrictTime (sampleHull_subset _ N),
    fun i t ht => ⟨hfullW i (sampleHull_subset _ N ht), ht⟩, rfl, rfl, ?_, ρ, hρ, ⟨?_⟩⟩
  · rintro ⟨t, htH, htP⟩
    have htW : t ∈ Icc a (T j₀ : ℝ) := sampleHull_subset _ N htH
    have hsP : (leastSample _ N ⟨t, htH⟩ : ℝ) ∈ samplePrefix T N ∩ Icc a (T j₀ : ℝ) :=
      (hpre' _).mp (leastSample _ N ⟨t, htH⟩).2
    have htS : t ∉ samplePrefix T N := fun h => htP ((hpre' t).mpr ⟨h, htW⟩)
    have hmin : ∀ s' ∈ samplePrefix T N, t ≤ s' → (leastSample _ N ⟨t, htH⟩ : ℝ) ≤ s' := by
      intro s' hs' hts'
      by_cases hs'W : s' ≤ T j₀
      · exact leastSample_le _ N ⟨t, htH⟩ ((hpre' s').mpr ⟨hs', htW.1.trans hts', hs'W⟩) hts'
      · exact (leastSample_le _ N ⟨t, htH⟩ hcW htW.2).trans (not_le.mp hs'W).le
    obtain ⟨e, he, hineq⟩ := hnear t _ (hWU htW) hsP.1 (le_leastSample _ N ⟨t, htH⟩) htS hmin
    refine ⟨e, he, fun i f => ?_⟩
    cases i
    · exact hineq false f
    · exact hineq true f
  · exact
      { positive := D₀.positive
        exceptional := ∅
        measurable_exceptional := nullMeasurableSet_empty
        exceptional_subset := empty_subset _
        retained := fun t ht => ⟨ht, notMem_empty t⟩
        defined := fun t ht =>
          ⟨⟨⟨hfullW false (samplePrefix_subset _ N ht.1),
              samplePrefix_subset_sampleHull _ N ht.1⟩, ht.1⟩,
            ⟨⟨hfullW true (samplePrefix_subset _ N ht.1),
              samplePrefix_subset_sampleHull _ N ht.1⟩, ht.1⟩⟩
        coupling := fun t => D₀.coupling ⟨t, D₀.retained ((hpre' t).mp t.2.1).1⟩
        isCoupling := fun t => D₀.isCoupling ⟨t, D₀.retained ((hpre' t).mp t.2.1).1⟩
        volume_le := by
          rw [measure_empty]
          exact zero_le
        kernel_cost_le := fun s t hst => D₀.kernel_cost_le
          ⟨s, D₀.retained ((hpre' s).mp s.2.1).1⟩ ⟨t, D₀.retained ((hpre' t).mp t.2.1).1⟩ hst }

end Extension

section Accuracy
variable {I : ℕ → Set ℝ} {Iinf : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}

/-- **ONE controlled class on a window, for the originals and the limit.** For original pairs
over intervals converging to `Iinf` in `F^{Iinf ∩ {T}}_{I n}(H, V, b, r)` and a limit pair fully
defined over `Iinf` in `F^{Iinf}_{Iinf}(H, V, b, r)`, every window `[c, d] ⊆ Iinf` has ONE pair of
constants `V'`, `b'` (with `b'` positive on `(0, 1]`, chosen before the data) such that eventually
the restricted originals, and the restricted limit, lie in `F^{[c,d]}_{[c,d]}(H, V', b', r)`.

Source: adapted from `exists_eventually_Icc_window_compactnessBounds` and
`eventually_window_compactnessBounds` (`PairVaryingConullLimit`, `PairWindowBounds`). Exactly what
changed: the limit pair is added; in the past-window case the ONE lower-bound function `b'` of
`exists_uniform_past_window_bounds` is applied to both the originals and the limit, and in the
retained-top case `CompactnessBounds.restrict_of_sSup_eq` is also applied to the limit. -/
theorem exists_window_compactnessBounds_with_limit (hI : ∀ n, (I n).OrdConnected)
    (hIinf : Iinf.OrdConnected) (hbdd : BddAbove Iinf) (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r)
    (Q : MetricFlowPair.{u} Iinf) (hQf : Q.IsFullyDefinedOn Iinf)
    (hQb : Q.CompactnessBounds Iinf H V b r) {c d : ℝ} (hcd : c ≤ d) (hW : Icc c d ⊆ Iinf) :
    ∃ V' : NNReal, ∃ b' : ℝ → ℝ, (∀ a ∈ Ioc (0 : ℝ) 1, 0 < b' a) ∧
      (∀ᶠ n in atTop, ∃ h : Icc c d ⊆ I n,
        ((P n).restrict h).CompactnessBounds (Icc c d) H V' b' r) ∧
      (Q.restrict hW).CompactnessBounds (Icc c d) H V' b' r := by
  have hsW : sSup (Icc c d) = d := csSup_Icc hcd
  rcases (le_csSup hbdd (hW ⟨hcd, le_rfl⟩)).lt_or_eq with hdT | hdT
  · have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    set T := sSup Iinf
    let L : NNReal := Real.toNNReal ((T - c) / r ^ 2)
    have hL : (L : ℝ) * r ^ 2 = T - c := by
      rw [Real.coe_toNNReal _ (div_nonneg (by linarith) hr2.le), div_mul_cancel₀ _ hr2.ne']
    let gap : ℝ := (T - d) / (2 * r ^ 2)
    have hgap : 0 < gap := div_pos (by linarith) (by positivity)
    have hgr : gap * r ^ 2 = (T - d) / 2 := by
      simp only [gap]
      field_simp
    obtain ⟨b', hb', hwin⟩ := exists_uniform_past_window_bounds.{u} H V L hgap
    refine ⟨V + H * L, b', fun a ha => (hb' a ha).1, ?_, ?_⟩
    · have hne : Iinf.Nonempty := ⟨c, hW ⟨le_rfl, hcd⟩⟩
      filter_upwards [eventually_subset_of_isCompact hI hmem isCompact_Icc hW,
        eventually_lt_sSup hsup hmem (show (T + d) / 2 < T by linarith) hne] with n hn htop
      refine ⟨hn, ?_⟩
      have hbI : BddAbove (I n) := ⟨T, fun _ hs => hsup n hs⟩
      have hTn : sSup (I n) ≤ T :=
        csSup_le ⟨d, hn ⟨hcd, le_rfl⟩⟩ fun _ hs => hsup n hs
      exact hwin (hI n) hbI hr (P n) (hP n) (hfull n) hn (by rw [hsW]; exact ⟨hcd, le_rfl⟩)
        (by rw [hsW]; linarith) (by rw [hsW]; linarith)
    · exact hwin hIinf hbdd hr Q hQb hQf hW (by rw [hsW]; exact ⟨hcd, le_rfl⟩)
        (by rw [hsW]; linarith) (by rw [hsW]; linarith)
  · subst hdT
    refine ⟨V, b, hb, eventually_top_window_compactnessBounds hI hsup hmem P hfull hP hcd hW, ?_⟩
    exact hQb.restrict_of_sSup_eq hIinf hbdd hW (hW.trans hQf) hsW fun h => hW h

/-- Over an empty ambient time set every positive radius is an actual comparison radius. -/
private def comparisonOfAmbientEmpty {ι : Type*} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
    {A J : Set ℝ} (C : Correspondence.{u, u} F A) (hA : A = ∅) (hJ : J ⊆ A) (i j : ι)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow) {ρ : ℝ} (hρ : 0 < ρ) :
    C.AdmissibleComparison i j μ ν J ρ where
  positive := hρ
  exceptional := ∅
  measurable_exceptional := nullMeasurableSet_empty
  exceptional_subset := empty_subset _
  retained t ht := (hA.subset (hJ ht)).elim
  defined t ht := (hA.subset ht.1).elim
  coupling t := (hA.subset t.2.1).elim
  isCoupling t := (hA.subset t.2.1).elim
  volume_le := by
    rw [measure_empty]
    exact zero_le
  kernel_cost_le s _ _ := (hA.subset s.2.1).elim

/-- **Windowed accuracy (one test set, one compact window).** Fix ONE sampler `T` of the limit
interval, right-dense and passing through every discontinuity of the limit mean `D`, compact
continuity stages `K` exhausting every compact window in measure, and windowed prefix extensions
`E n` whose prefix lengths tend to infinity, with old radii and prefix mean errors at most
`1 / (N n + 1)`, over windows `U n` which eventually contain every compact interval of `Iinf`
whose top is a sample. Then for EVERY compact `J` on which `D` is continuous (only `J ∩ Iinf`
matters) and EVERY compact interval `[a, c] ⊆ Iinf`, the within-distance retaining `J ∩ [a, c]`
in the restriction of `E n` to `[a, c]` is eventually at most `ε r`.

Source: the windowed restatement of P-E's `eventually_fDistanceWithin_le_of_isPrefixExtension`
(`PairTimewiseLimitFixed`), which is applied UNCHANGED on the window `[a, d]`, `d = T j₀ ≥ c`:
to the restricted originals (index shifted), the restricted limit, the capped sampler, the window
parts of the stages and the restricted lowered extensions
(`IsWindowedPrefixExtension.isPrefixExtension_lower`), in ONE window class
(`exists_window_compactnessBounds_with_limit`). -/
theorem eventually_fDistanceWithin_le_of_isWindowedPrefixExtension
    (hI : ∀ n, (I n).OrdConnected) (hIinf : Iinf.OrdConnected) (hbdd : BddAbove Iinf)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf)) (hmem : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n)
    (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r)
    (Q : MetricFlowPair.{u} Iinf) (hQt : Q.times = Iinf)
    (hQb : Q.CompactnessBounds Iinf H V b r) (D : Iinf → ℝ)
    (hlim : ∀ t : Iinf, Tendsto (fun n => (P n).meanDistanceAt t) atTop (𝓝 (D t)))
    (hQm : ∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩)
    (hDm : ∀ s t : Iinf, s ≤ t → D s ≤ D t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s)))
    (T : ℕ → Iinf) (hright : ∀ t : Iinf, ∀ ε > 0, ∃ j, t ≤ T j ∧ (T j : ℝ) < t + ε)
    (hdisc : ∀ t : Iinf, ¬ ContinuousAt D t → t ∈ range T)
    (K : ℕ → Set ℝ)
    (hK : ∀ k, IsCompact (K k) ∧ K k ⊆ Iinf ∧ ContinuousOn D {t | (t : ℝ) ∈ K k})
    (hKv : ∀ a c : ℝ, Icc a c ⊆ Iinf → Tendsto (fun k => volume (Icc a c \ K k)) atTop (𝓝 0))
    (Nseq : ℕ → ℕ) (hN : Tendsto Nseq atTop atTop) (U : ℕ → Set ℝ)
    (hU : ∀ (a : ℝ) (j : ℕ), Icc a (T j : ℝ) ⊆ Iinf → ∀ᶠ n in atTop, Icc a (T j : ℝ) ⊆ U n)
    (E : ∀ n, Correspondence.{u, u} (fun b => (varyingFamily P Q (starIndex n b)).flow) (U n))
    (hE : ∀ᶠ n in atTop,
      IsWindowedPrefixExtension P Q n T (Nseq n) (U n) (1 / ((Nseq n : ℝ) + 1)) (E n) ∧
      ∀ j < Nseq n, |(P n).meanDistanceAt (T j) - D (T j)| ≤ 1 / ((Nseq n : ℝ) + 1))
    {J : Set ℝ} (hJ : IsCompact J) (hDJ : ContinuousOn D {t | (t : ℝ) ∈ J})
    {a c : ℝ} (hac : Icc a c ⊆ Iinf) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ h : Icc a c ⊆ U n,
      ((E n).restrictTime h).fDistanceWithin false true (P n).conjugate Q.conjugate
        (J ∩ Icc a c) ≤ ENNReal.ofReal (ε * r) := by
  classical
  rcases lt_or_ge c a with hca | hac'
  · -- An empty test window.
    have he : Icc a c = ∅ := Icc_eq_empty (not_le.mpr hca)
    refine Eventually.of_forall fun n => ⟨he.symm ▸ empty_subset _, ?_⟩
    exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
      (comparisonOfAmbientEmpty _ he
      inter_subset_right false true _ _ (by positivity))
  -- The window `[a, d]`, with `d ≥ c` a sample.
  have haI : a ∈ Iinf := hac ⟨le_rfl, hac'⟩
  have hcI : c ∈ Iinf := hac ⟨hac', le_rfl⟩
  obtain ⟨j₀, hcj, -⟩ := hright ⟨c, hcI⟩ 1 one_pos
  have hcj' : c ≤ (T j₀ : ℝ) := hcj
  have had : a ≤ (T j₀ : ℝ) := hac'.trans hcj'
  have hW : Icc a (T j₀ : ℝ) ⊆ Iinf := hIinf.out haI (T j₀).2
  -- ONE window class for the originals and the limit.
  obtain ⟨V', b', hb', hPev, hQ'⟩ := exists_window_compactnessBounds_with_limit hI hIinf hbdd
    hsup hmem hr hb P hfull hP Q hQt.symm.subset hQb had hW
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hPev
  choose h₁ hP₀ using fun m => hn₀ (m + n₀) (Nat.le_add_left n₀ m)
  -- P-E's data on the fixed window.
  let P₀ : ℕ → MetricFlowPair.{u} (Icc a (T j₀ : ℝ)) := fun m => (P (m + n₀)).restrict (h₁ m)
  let Q₀ : MetricFlowPair.{u} (Icc a (T j₀ : ℝ)) := Q.restrict hW
  let D' : Icc a (T j₀ : ℝ) → ℝ := fun t => D ⟨t, hW t.2⟩
  let T' := capSampler T (⟨T j₀, had, le_rfl⟩ : Icc a (T j₀ : ℝ))
  let K' : ℕ → Set ℝ := fun k => K k ∩ Icc a (T j₀ : ℝ)
  let Nseq' : ℕ → ℕ := fun m => Nseq (m + n₀)
  have hN' : Tendsto Nseq' atTop atTop := hN.comp (tendsto_add_atTop_nat n₀)
  let Ehat : ∀ m, BinaryCorrespondence.{u, u} (P₀ m) Q₀ := fun m =>
    if hm : Icc a (T j₀ : ℝ) ⊆ U (m + n₀) then
      lowerVarying P Q (m + n₀) (h₁ m) hW ((E (m + n₀)).restrictTime hm)
    else BinaryCorrespondence.disjoint _ _
  have hlim' : ∀ t : Icc a (T j₀ : ℝ), Tendsto
      (fun m => (P₀ m).conjugate.meanDistance ⟨t, (hP₀ m).fully t.2⟩) atTop (𝓝 (D' t)) := by
    intro t
    refine ((hlim ⟨t, hW t.2⟩).comp (tendsto_add_atTop_nat n₀)).congr fun m => ?_
    exact meanDistanceAt_of_mem _ ((hP₀ m).fully t.2).2
  have hQm' : ∀ t : Icc a (T j₀ : ℝ), Q₀.conjugate.meanDistance ⟨t, hQ'.fully t.2⟩ = D' t :=
    fun t => hQm ⟨t, (hQ'.fully t.2).2⟩
  have hDm' : ∀ s t : Icc a (T j₀ : ℝ), s ≤ t →
      D' s ≤ D' t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) :=
    fun s t hst => hDm ⟨s, hW s.2⟩ ⟨t, hW t.2⟩ hst
  have hK' : ∀ k, IsCompact (K' k) ∧ K' k ⊆ Icc a (T j₀ : ℝ) ∧
      ContinuousOn D' {t | (t : ℝ) ∈ K' k} := fun k =>
    ⟨(hK k).1.inter_right isClosed_Icc, inter_subset_right,
      (hK k).2.2.comp (continuous_inclusion hW).continuousOn fun _ ht => ht.1⟩
  have hKv' : Tendsto (fun k => volume (Icc a (T j₀ : ℝ) \ K' k)) atTop (𝓝 0) :=
    (hKv a _ hW).congr fun k => by simp only [K', sdiff_inter_self_eq_sdiff]
  have hE' : ∀ᶠ m in atTop,
      IsPrefixExtension (hP₀ m) hQ' T' (Nseq' m) (1 / ((Nseq' m : ℝ) + 1)) (Ehat m) ∧
      ∀ j < Nseq' m, |(P₀ m).conjugate.meanDistance ⟨T' j, (hP₀ m).fully (T' j).2⟩ -
        D' (T' j)| ≤ 1 / ((Nseq' m : ℝ) + 1) := by
    filter_upwards [(tendsto_add_atTop_nat n₀).eventually hE,
      (tendsto_add_atTop_nat n₀).eventually (hU a j₀ hW), hN'.eventually_gt_atTop j₀] with
      m hEm hUm hjm
    obtain ⟨hext, herr⟩ := hEm
    have hEhat : Ehat m = lowerVarying P Q (m + n₀) (h₁ m) hW ((E (m + n₀)).restrictTime hUm) :=
      dite_eq_left hUm
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hEhat]
      exact hext.isPrefixExtension_lower hjm had hUm (h₁ m) hW (hP₀ m) hQ'
    · have hval (k : ℕ) (hk : (T' j : ℝ) = T k) (hkN : k < Nseq' m) :
          |(P₀ m).conjugate.meanDistance ⟨T' j, (hP₀ m).fully (T' j).2⟩ - D' (T' j)| ≤
            1 / ((Nseq' m : ℝ) + 1) := by
        have h2 : D' (T' j) = D (T k) := congrArg D (Subtype.ext hk)
        have h3 : (P₀ m).conjugate.meanDistance ⟨T' j, (hP₀ m).fully (T' j).2⟩ =
            (P (m + n₀)).meanDistanceAt (T k) := by
          rw [← hk]
          exact (meanDistanceAt_of_mem _ ((hP₀ m).fully (T' j).2).2).symm
        rw [h2, h3]
        exact herr k hkN
      by_cases hjW : (T j : ℝ) ∈ Icc a (T j₀ : ℝ)
      · exact hval j (capSampler_of_mem T _ hjW) hj
      · exact hval j₀ (capSampler_of_notMem T _ hjW) hjm
  -- P-E's accuracy lemma, applied unchanged on the window.
  have hJ' : IsCompact (J ∩ Icc a c) := hJ.inter_right isClosed_Icc
  have hJ'W : J ∩ Icc a c ⊆ Icc a (T j₀ : ℝ) := fun t ht => ⟨ht.2.1, ht.2.2.trans hcj'⟩
  have hDJ' : ContinuousOn D' {t : Icc a (T j₀ : ℝ) | (t : ℝ) ∈ J ∩ Icc a c} :=
    hDJ.comp (continuous_inclusion hW).continuousOn fun _ ht => ht.1
  have hacc := eventually_fDistanceWithin_le_of_isPrefixExtension ordConnected_Icc bddAbove_Icc
    hr (fun x hx => hb' x ⟨hx.1, hx.2.le⟩) P₀ Q₀ hP₀ hQ' D' hlim' hQm' hDm' T'
    (capSampler_right_dense hright hW had)
    (capSampler_disc hdisc hW (⟨T j₀, had, le_rfl⟩ : Icc a (T j₀ : ℝ))) K' hK' hKv' Nseq' hN'
    Ehat hE' hJ' hJ'W hDJ' hε
  -- Back to the windowed extensions.
  have hac_d : Icc a c ⊆ Icc a (T j₀ : ℝ) := Icc_subset_Icc_right hcj'
  have hfin : ∀ᶠ m in atTop, ∃ h : Icc a c ⊆ U (m + n₀),
      ((E (m + n₀)).restrictTime h).fDistanceWithin false true (P (m + n₀)).conjugate
        Q.conjugate (J ∩ Icc a c) ≤ ENNReal.ofReal (ε * r) := by
    filter_upwards [hacc, (tendsto_add_atTop_nat n₀).eventually (hU a j₀ hW)] with m hm hUm
    have hEhat : Ehat m = lowerVarying P Q (m + n₀) (h₁ m) hW ((E (m + n₀)).restrictTime hUm) :=
      dite_eq_left hUm
    rw [hEhat] at hm
    refine ⟨hac_d.trans hUm, ?_⟩
    calc _ ≤ ((E (m + n₀)).restrictTime hUm).fDistanceWithin false true (P (m + n₀)).conjugate
          Q.conjugate (J ∩ Icc a c) :=
          fDistanceWithin_restrictTime_le_of_subset (E (m + n₀)) hUm (hac_d.trans hUm) hac_d
            measurableSet_Icc.nullMeasurableSet fun t ht => ⟨ht, ht.2⟩
      _ ≤ _ := fDistanceWithin_le_lowerVarying P Q (m + n₀) (h₁ m) hW _ _
      _ ≤ _ := hm
  obtain ⟨M, hM⟩ := eventually_atTop.mp hfin
  filter_upwards [eventually_ge_atTop (M + n₀)] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + n₀ := ⟨n - n₀, by omega⟩
  exact hM m (by omega)

end Accuracy
end Bamler.MetricFlowPair
