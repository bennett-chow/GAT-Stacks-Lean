/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairAllTimeLimit
import RicciFlow.Bamler.MetricFlow.PairIntrinsicWithin
import RicciFlow.Bamler.MetricFlow.PairMeanSampling
import RicciFlow.Bamler.MetricFlow.CorrespondenceAmbientTime
import RicciFlow.Bamler.MetricFlow.CorrespondenceTimewiseStep
import RicciFlow.Bamler.MetricFlow.PairTimewisePrefix
import RicciFlow.Order.Filter.DiagonalEventually
import RicciFlow.Analysis.Order.PrescribedForwardSampling
/-! # Time-wise convergence to the all-times limit on a fixed finite interval

Journal Theorem 7.7 (Inventiones 2023, p. 1225; proof pp. 1234-1236; arXiv label
`Thm_compactness_CF_conv_timewise`, uniformity construction at lines 4640-4674), core
analytic step on ONE fixed finite-volume interval `I` bounded above, with the original pairs
fully defined on `I`.

The accepted all-times producer
`Bamler.MetricFlowPair.exists_alltime_subsequence_limit_with_mean_of_full_bounds` supplies one
subsequence, the pointwise limit mean `D` at every time, compact continuity stages `K` with
conull union retaining every discontinuity of `D`, and the actual limit pair `Q` with
`Q.times = I` and mean exactly `D`. Here a FRESH correspondence is constructed before every
test set, by the source's second construction:

* ONE sampler `T : ℕ → I` enumerates a countable set of retained times (the prescribed set,
  the retained supremum, all rational times and all discontinuities of `D`); it is
  right-dense at every time (`exists_sampler_of_countable`);
* for each index `n`, a prefix length `N n → ∞` is chosen diagonally; the original pairs
  converge on the finite prefix (it lies in one stage), so a near-optimal actual binary
  correspondence on the prefix exists, and the original means are close to `D` there;
* ONE exact near-minimal extension of it over the hull of the prefix, for the least forward
  sample selector, followed by an exact ambient-time extension to `I`, is fixed before every
  accuracy parameter and test set (`IsPrefixExtension`, `exists_isPrefixExtension`);
* the extensions are glued into ONE complete separable correspondence by star gluing.

For a test set `J`, a depth-restricted Lemma 7.9 step is applied in that SAME extension with
the good set `J ∪ K m` for one large stage `K m`; the sampler is controlled uniformly on `J` and
on the stage by prescribed forward sampling, and the original means converge uniformly there
(`eventually_fDistanceWithin_le_of_isPrefixExtension`). Near a retained supremum, new good
times use the retained terminal strip of the three-branch step
(`exists_threshold_for_ambient_comparisons_on_past_window_or_top_strip`); its width is chosen
from the terminal threshold and from the continuity of `D` on `J` and on the stage, and the
other new times round into a past window with a positive top gap.

The headline `exists_timewise_limit_of_full_bounds` covers EVERY compact `J ⊆ I` on which `D`
is continuous, with ONE correspondence chosen before all test sets. In particular convergence
is time-wise at EVERY time of `I` (`J = {t}`), including discontinuity times of `D` and a
retained supremum, and it is normal (`J = ∅`). The earlier checkpoint
`exists_timewise_limit_of_full_bounds_of_le`, for test sets lying below some `c < sSup I` apart
from the supremum itself, is kept with its statement; it uses only the past-window step
(`exists_threshold_for_ambient_comparisons_on_past_window`).

Source deviations. The printed exhaustion with union `I \ Q` is not used (it fails for dense
bad sets); the depth-free Lemma 7.9 threshold is not used (the depth and top gap of each
compact test set are explicit). The source's test-set condition, continuity of the restricted
limit flow on `J`, is stated here as continuity of the limit mean `D` on `J`; for the whole
domain the two agree by Theorem 4.9 (the time-continuity iff of the all-times theorem), and
their identification for restrictions to `J` is not formalized here. Varying intervals,
unbounded past and uniqueness are not treated here.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u v

/-- The controlled bounds of two pairs give those of their ordered binary family. -/
theorem binaryFamily_compactnessBounds {I J : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    {P Q : MetricFlowPair.{u} I} (hP : P.CompactnessBounds J H V b r)
    (hQ : Q.CompactnessBounds J H V b r) :
    ∀ i, (binaryFamily P Q i).CompactnessBounds J H V b r
  | false => hP
  | true => hQ

/-- `Ehat` is the ambient extension, to the whole interval, of ONE exact near-minimal
extension over the hull of the first `N` samples of an old binary correspondence on those
samples, near-minimal for the least forward sample selector, and the old correspondence has
an actual comparison retaining the samples of radius below `a`. -/
def IsPrefixExtension {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    {P Q : MetricFlowPair.{u} I} (hP : P.CompactnessBounds I H V b r)
    (hQ : Q.CompactnessBounds I H V b r) (T : ℕ → I) (N : ℕ) (a : ℝ)
    (Ehat : BinaryCorrespondence.{u, u} P Q) : Prop :=
  ∃ (C : Correspondence.{u, u} (fun i => (binaryFamily P Q i).flow) (samplePrefix T N))
    (hC : C.IsFullyDefinedOn (samplePrefix T N))
    (E : Correspondence.{u, u} (fun i => (binaryFamily P Q i).flow) (sampleHull T N))
    (hE : E.IsFullyDefinedOn (sampleHull T N)),
    E.restrictTime (samplePrefix_subset_sampleHull T N) = C ∧
    Ehat.restrictTime (sampleHull_subset T N) = E ∧
    (∀ t : (sampleHull T N \ samplePrefix T N : Set ℝ),
      ∃ e : C.Space (leastSample T N ⟨t, t.2.1⟩) → E.Space ⟨t, t.2.1⟩,
        Isometry e ∧ ∀ i : Bool, ∀ f : Metric.CommonEmbedding
            ((binaryFamily P Q i).flow.Slice ⟨t, (binaryFamily_compactnessBounds hP hQ i).fully
              (sampleHull_subset T N t.2.1)⟩)
            ((binaryFamily P Q i).flow.Slice ⟨leastSample T N ⟨t, t.2.1⟩,
              (binaryFamily_compactnessBounds hP hQ i).fully (sampleHull_subset T N
                (samplePrefix_subset_sampleHull T N (leastSample T N ⟨t, t.2.1⟩).2))⟩),
          (∫⁻ y, ∫⁻ x, edist (E.embedding i ⟨t, hE i t.2.1⟩ x)
            (e (C.embedding i ⟨leastSample T N ⟨t, t.2.1⟩,
              hC i (leastSample T N ⟨t, t.2.1⟩).2⟩ y))
            ∂(binaryFamily P Q i).flow.kernel ⟨t, (binaryFamily_compactnessBounds hP hQ i).fully
                (sampleHull_subset T N t.2.1)⟩
              ⟨leastSample T N ⟨t, t.2.1⟩, (binaryFamily_compactnessBounds hP hQ i).fully
                (sampleHull_subset T N
                  (samplePrefix_subset_sampleHull T N (leastSample T N ⟨t, t.2.1⟩).2))⟩
              (le_leastSample T N ⟨t, t.2.1⟩) y
            ∂((binaryFamily P Q i).conjugate.probability ⟨leastSample T N ⟨t, t.2.1⟩,
              (binaryFamily_compactnessBounds hP hQ i).fully (sampleHull_subset T N
                (samplePrefix_subset_sampleHull T N (leastSample T N ⟨t, t.2.1⟩).2))⟩ :
              Measure _)) ≤
          (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
            ∂(binaryFamily P Q i).flow.kernel ⟨t, (binaryFamily_compactnessBounds hP hQ i).fully
                (sampleHull_subset T N t.2.1)⟩
              ⟨leastSample T N ⟨t, t.2.1⟩, (binaryFamily_compactnessBounds hP hQ i).fully
                (sampleHull_subset T N
                  (samplePrefix_subset_sampleHull T N (leastSample T N ⟨t, t.2.1⟩).2))⟩
              (le_leastSample T N ⟨t, t.2.1⟩) y
            ∂((binaryFamily P Q i).conjugate.probability ⟨leastSample T N ⟨t, t.2.1⟩,
              (binaryFamily_compactnessBounds hP hQ i).fully (sampleHull_subset T N
                (samplePrefix_subset_sampleHull T N (leastSample T N ⟨t, t.2.1⟩).2))⟩ :
              Measure _)) +
            ENNReal.ofReal (Real.sqrt ((leastSample T N ⟨t, t.2.1⟩ : ℝ) - t))) ∧
    ∃ ρ : ℝ, ρ < a ∧
      Nonempty (C.AdmissibleComparison false true P.conjugate Q.conjugate (samplePrefix T N) ρ)

/-- Every old binary comparison retaining the first `N` samples, of radius below `a`, gives
ONE prefix extension, chosen before every accuracy parameter and every test set. -/
theorem exists_isPrefixExtension {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    {P Q : MetricFlowPair.{u} I} (hP : P.CompactnessBounds I H V b r)
    (hQ : Q.CompactnessBounds I H V b r) (T : ℕ → I) (N : ℕ) {a ρ : ℝ} (hρ : ρ < a)
    (C' : BinaryCorrespondence.{u, u} P Q)
    (D : C'.AdmissibleComparison false true P.conjugate Q.conjugate (samplePrefix T N) ρ) :
    ∃ Ehat : BinaryCorrespondence.{u, u} P Q, IsPrefixExtension hP hQ T N a Ehat := by
  have hPQ := binaryFamily_compactnessBounds hP hQ
  let C := C'.restrictTime (samplePrefix_subset T N)
  have hC : C.IsFullyDefinedOn (samplePrefix T N) := by
    intro i t ht
    refine ⟨?_, ht⟩
    cases i
    · exact (D.subset_commonTimes ht).1
    · exact (D.subset_commonTimes ht).2
  obtain ⟨E, hE, hold, hm⟩ := C.exists_exact_near_minimal_extension
    (fun i => (binaryFamily P Q i).conjugate) (samplePrefix_subset_sampleHull T N)
    (fun i => (sampleHull_subset T N).trans (hPQ i).fully) hC
    (fun t => leastSample T N ⟨t, t.2.1⟩) (fun t => lt_leastSample T N ⟨t, t.2.1⟩ t.2.2)
  obtain ⟨Ehat, -, hEhat⟩ := E.exists_exact_ambient_time_extension (sampleHull_subset T N)
  exact ⟨Ehat, C, hC, E, hE, hold, hEhat, hm, ρ, hρ,
    ⟨D.restrictRetained (samplePrefix_subset T N) subset_rfl⟩⟩

/-- A compact real set inside `I` is compact as a set of times of `I`. -/
theorem isCompact_setOf_coe_mem {I K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) :
    IsCompact {t : I | (t : ℝ) ∈ K} := by
  rw [Subtype.isCompact_iff]
  convert hK
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hx
    exact ⟨⟨x, hKI hx⟩, hx, rfl⟩

/-- Mean distances at equal actual times agree. -/
private theorem meanDistance_congr {I : Set ℝ} (P : MetricFlowPair.{u} I) {x y : ℝ} (h : x = y)
    (hx : x ∈ P.times) (hy : y ∈ P.times) :
    P.conjugate.meanDistance ⟨x, hx⟩ = P.conjugate.meanDistance ⟨y, hy⟩ := by
  subst h
  rfl

/-- **One test set, top isolated.** Fix ONE sampler `T`, right-dense in `I` and passing through
every discontinuity of the limit mean `D`, and prefix extensions `Ehat n` whose prefix lengths
tend to infinity, whose old radii and prefix mean errors are at most `1 / (N n + 1)`. Then for
every compact set `J ⊆ I` on which `D` is continuous and which lies below some `c < sSup I`
apart from possibly `sSup I` itself, the within-distance retaining `J` in `Ehat n` is
eventually at most `ε r`. -/
theorem eventually_fDistanceWithin_le_of_isPrefixExtension_of_le
    {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hr : 0 < r)
    (P₀ : ℕ → MetricFlowPair.{u} I) (Q : MetricFlowPair.{u} I)
    (hP₀ : ∀ n, (P₀ n).CompactnessBounds I H V b r) (hQ : Q.CompactnessBounds I H V b r)
    (D : I → ℝ)
    (hlim : ∀ t : I, Tendsto (fun n => (P₀ n).conjugate.meanDistance ⟨t, (hP₀ n).fully t.2⟩)
      atTop (𝓝 (D t)))
    (hQm : ∀ t : I, Q.conjugate.meanDistance ⟨t, hQ.fully t.2⟩ = D t)
    (hDm : ∀ s t : I, s ≤ t → D s ≤ D t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s)))
    (T : ℕ → I) (hright : ∀ t : I, ∀ ε > 0, ∃ j, t ≤ T j ∧ (T j : ℝ) < t + ε)
    (hdisc : ∀ t : I, ¬ ContinuousAt D t → t ∈ range T)
    (K : ℕ → Set ℝ)
    (hK : ∀ m, IsCompact (K m) ∧ K m ⊆ I ∧ ContinuousOn D {t | (t : ℝ) ∈ K m})
    (hKv : Tendsto (fun m => volume (I \ K m)) atTop (𝓝 0))
    (Nseq : ℕ → ℕ) (hN : Tendsto Nseq atTop atTop)
    (Ehat : ∀ n, BinaryCorrespondence.{u, u} (P₀ n) Q)
    (hE : ∀ᶠ n in atTop,
      IsPrefixExtension (hP₀ n) hQ T (Nseq n) (1 / ((Nseq n : ℝ) + 1)) (Ehat n) ∧
      ∀ j < Nseq n, |(P₀ n).conjugate.meanDistance ⟨T j, (hP₀ n).fully (T j).2⟩ - D (T j)| ≤
        1 / ((Nseq n : ℝ) + 1))
    {J : Set ℝ} (hJ : IsCompact J) (hJI : J ⊆ I) (hDJ : ContinuousOn D {t | (t : ℝ) ∈ J})
    {c : ℝ} (hc : c < sSup I) (hJc : J ⊆ Iic c ∪ {sSup I})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (Ehat n).fDistanceWithin false true (P₀ n).conjugate Q.conjugate J ≤
      ENNReal.ofReal (ε * r) := by
  have hIT (t : ℝ) (ht : t ∈ I) : t ≤ sSup I := le_csSup hbounded ht
  -- Volume budget: a top strip and a large compact stage.
  set w := (ε * r) ^ 2 with hw
  have hwpos : 0 < w := by positivity
  set c' := max c (sSup I - w / 8) with hc'
  have hc'T : c' < sSup I := max_lt hc (by linarith)
  have hcc' : c ≤ c' := le_max_left _ _
  have hvolTop : volume (I ∩ Ioi c') ≤ ENNReal.ofReal (w / 8) := by
    calc volume (I ∩ Ioi c') ≤ volume (Ioc c' (sSup I)) :=
          measure_mono fun t ht => ⟨ht.2, hIT t ht.1⟩
      _ = ENNReal.ofReal (sSup I - c') := Real.volume_Ioc
      _ ≤ ENNReal.ofReal (w / 8) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_max_right c (sSup I - w / 8)])
  obtain ⟨m, hm⟩ : ∃ m, volume (I \ K m) ≤ ENNReal.ofReal (w / 4) :=
    ((hKv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))).exists).imp
      fun _ h => h.le
  obtain ⟨hKm, hKmI, hDKm⟩ := hK m
  set K' := K m ∩ Iic c' with hK'def
  have hK' : IsCompact K' := hKm.inter_right isClosed_Iic
  have hK'I : K' ⊆ I := inter_subset_left.trans hKmI
  set G := J ∪ K' with hGdef
  have hG : IsCompact G := hJ.union hK'
  have hGI : G ⊆ I := union_subset hJI hK'I
  have hvolG : volume (I \ G) ≤ ENNReal.ofReal (3 * w / 8) := by
    calc volume (I \ G) ≤ volume ((I \ K m) ∪ (I ∩ Ioi c')) := by
          apply measure_mono
          intro t ⟨htI, htG⟩
          by_cases htK : t ∈ K m
          · exact Or.inr ⟨htI, show c' < t from lt_of_not_ge fun h => htG (Or.inr ⟨htK, h⟩)⟩
          · exact Or.inl ⟨htI, htK⟩
      _ ≤ volume (I \ K m) + volume (I ∩ Ioi c') := measure_union_le _ _
      _ ≤ ENNReal.ofReal (w / 4) + ENNReal.ofReal (w / 8) := add_le_add hm hvolTop
      _ = ENNReal.ofReal (3 * w / 8) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  -- Past depth and top gap.
  obtain ⟨a₀, ha₀⟩ := hG.bddBelow
  set L : NNReal := Real.toNNReal ((sSup I - a₀) / r ^ 2) with hLdef
  have hr2 : 0 < r ^ 2 := by positivity
  have hL (t : ℝ) (ht : t ∈ G) : sSup I - (L : ℝ) * r ^ 2 ≤ t := by
    have h1 : (sSup I - a₀) / r ^ 2 ≤ (L : ℝ) := Real.le_coe_toNNReal _
    have h2 : sSup I - a₀ ≤ (L : ℝ) * r ^ 2 := by
      rwa [div_le_iff₀ hr2] at h1
    linarith [ha₀ ht]
  set gap := (sSup I - c') / (2 * r ^ 2) with hgapdef
  have hgap : 0 < gap := div_pos (by linarith) (by positivity)
  have hgapr : gap * r ^ 2 = (sSup I - c') / 2 := by
    rw [hgapdef]
    field_simp
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_threshold_for_ambient_comparisons_on_past_window.{u, u} H V L hgap hε
  set η := min (min (δ * r ^ 2) ((sSup I - c') / 2)) (δ * r / 3) with hηdef
  have hη : 0 < η := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
  have hη1 : η ≤ δ * r ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ (sSup I - c') / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ δ * r / 3 := min_le_right _ _
  -- Prescribed forward sampling on the two compact continuity sets.
  have hJ' := isCompact_setOf_coe_mem hJ hJI
  have hK'' := isCompact_setOf_coe_mem hK' hK'I
  have hDK' : ContinuousOn D {t : I | (t : ℝ) ∈ K'} := hDKm.mono fun _ ht => ht.1
  have hω : ContinuousAt (fun x : ℝ => Real.sqrt ((H : ℝ) * x)) 0 :=
    (by fun_prop : Continuous fun x : ℝ => Real.sqrt ((H : ℝ) * x)).continuousAt
  have hω0 : Real.sqrt ((H : ℝ) * 0) = 0 := by simp
  have hsJ := hJ'.eventually_prescribed_forward_sampling hDJ hω hω0 hDm T
    (fun t _ => hright t) (fun t _ => hdisc t) hη
  have hsK := hK''.eventually_prescribed_forward_sampling hDK' hω hω0 hDm T
    (fun t _ => hright t) (fun t _ => hdisc t) hη
  -- Uniform convergence of the original means on the two sets.
  have huJ := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_mean_of_compactnessBounds hI hbounded P₀ hP₀ hJ' D hDJ
      (fun t _ => hlim t)) (δ * r / 3) (by positivity)
  have huK := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_mean_of_compactnessBounds hI hbounded P₀ hP₀ hK'' D hDK'
      (fun t _ => hlim t)) (δ * r / 3) (by positivity)
  -- The retained supremum is eventually a prefix sample.
  have htop : ∀ᶠ n in atTop, sSup I ∈ I → sSup I ∈ samplePrefix T (Nseq n) := by
    by_cases hT : sSup I ∈ I
    · obtain ⟨j, hj1, -⟩ := hright ⟨sSup I, hT⟩ 1 one_pos
      have hj : (T j : ℝ) = sSup I := le_antisymm (hIT _ (T j).2) hj1
      filter_upwards [hN.eventually_gt_atTop j] with n hn _
      exact ⟨j, hn, hj⟩
    · exact Eventually.of_forall fun _ h => absurd h hT
  have hsmall : ∀ᶠ n in atTop, 1 / ((Nseq n : ℝ) + 1) ≤ δ * r / 3 := by
    have h0 : Tendsto (fun n => 1 / ((Nseq n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
    exact h0.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hE, hN.eventually hsJ, hN.eventually hsK, huJ, huK, htop, hsmall] with
    n hEn hsJn hsKn huJn huKn htopn hsmalln
  obtain ⟨⟨C, hC, E, hEf, hold, hEhat, hnear, ρ, hρ, ⟨D₀⟩⟩, herr⟩ := hEn
  -- Every good time is sampled forward with small time and mean increments.
  have hsample (t : ℝ) (htG : t ∈ G) : ∃ k < (Nseq n), t ≤ T k ∧
      (∀ j < (Nseq n), t ≤ T j → (T k : ℝ) ≤ T j) ∧ (T k : ℝ) - t ≤ η ∧
      D (T k) - D ⟨t, hGI htG⟩ ≤ η := by
    rcases htG with htJ | htK
    · exact hsJn ⟨t, hJI htJ⟩ htJ
    · exact hsKn ⟨t, hK'I htK⟩ htK
  have hGA : G ⊆ sampleHull T (Nseq n) := by
    intro t htG
    obtain ⟨k, hk, htk, -⟩ := hsample t htG
    exact ⟨hGI htG, k, hk, htk⟩
  have hsel (t : sampleHull T (Nseq n)) (htG : (t : ℝ) ∈ G) : ∃ k < (Nseq n),
      (leastSample T (Nseq n) t : ℝ) = T k ∧ (t : ℝ) ≤ T k ∧ (T k : ℝ) - t ≤ η ∧
        D (T k) - D ⟨t, hGI htG⟩ ≤ η := by
    obtain ⟨k, hk, htk, hmin, htime, hmean⟩ := hsample t htG
    exact ⟨k, hk, leastSample_eq T (Nseq n) t hk htk hmin, htk, htime, hmean⟩
  -- New good times lie at or below `c'`.
  have hlow (t : ℝ) (htG : t ∈ G) (htB : t ∉ samplePrefix T (Nseq n)) : t ≤ c' := by
    rcases htG with htJ | htK
    · rcases hJc htJ with h | h
      · exact (show t ≤ c from h).trans hcc'
      · exact absurd ((show t = sSup I from h) ▸ htopn (h ▸ hJI htJ)) htB
    · exact htK.2
  have hPQ := binaryFamily_compactnessBounds (hP₀ n) hQ
  have hmeasA : MeasurableSet (sampleHull T (Nseq n)) := by
    rw [sampleHull_eq]
    exact hI.measurableSet.inter
      (MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_Iic)
  have hmeasGB : MeasurableSet (G ∪ samplePrefix T (Nseq n)) :=
    hG.isClosed.measurableSet.union (samplePrefix_finite T (Nseq n)).measurableSet
  have hvol : volume (I \ sampleHull T (Nseq n)) +
      volume (sampleHull T (Nseq n) \ (G ∪ samplePrefix T (Nseq n))) ≤
      ENNReal.ofReal ((ε * r) ^ 2) := by
    have h1 : volume (I \ sampleHull T (Nseq n)) ≤ volume (I \ G) :=
      measure_mono (sdiff_subset_sdiff_right hGA)
    have h2 : volume (sampleHull T (Nseq n) \ (G ∪ samplePrefix T (Nseq n))) ≤ volume (I \ G) :=
      measure_mono fun t ht => ⟨(sampleHull_subset T (Nseq n)) ht.1, fun h => ht.2 (Or.inl h)⟩
    calc _ ≤ ENNReal.ofReal (3 * w / 8) + ENNReal.ofReal (3 * w / 8) :=
          add_le_add (h1.trans hvolG) (h2.trans hvolG)
      _ = ENNReal.ofReal (3 * w / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal w := ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨D', -⟩ := hacc hI hbounded hr (binaryFamily (P₀ n) Q) hPQ
    (sampleHull_subset T (Nseq n)) (samplePrefix_subset_sampleHull T (Nseq n)) hGA C hC E hEf hold
    (Ehat n) hEhat (leastSample T (Nseq n)) (leastSample_mono T (Nseq n))
    (le_leastSample T (Nseq n)) (fun t ht => leastSample_of_mem T (Nseq n) t ht) hnear
    (fun t htG htB => by
      obtain ⟨k, -, hk, -, htime, -⟩ := hsel t htG
      rw [hk]
      exact htime.trans hη1)
    (fun t htG htB => by
      obtain ⟨k, -, hk, htk, htime, -⟩ := hsel t htG
      have hlt := hlow t htG htB
      rw [hk]
      constructor
      · linarith [hL t htG]
      · linarith)
    (fun t htG htB i => by
      obtain ⟨k, hk, hkeq, -, -, hDk⟩ := hsel t htG
      cases i
      · change (P₀ n).conjugate.meanDistance ⟨(leastSample T (Nseq n) t : ℝ),
            (hP₀ n).fully (samplePrefix_subset T (Nseq n) (leastSample T (Nseq n) t).2)⟩ -
          (P₀ n).conjugate.meanDistance ⟨(t : ℝ), (hP₀ n).fully (hGI htG)⟩ ≤ δ * r
        rw [meanDistance_congr (P₀ n) hkeq _ ((hP₀ n).fully (T k).2)]
        have he := herr k hk
        have hut : dist (D ⟨t, hGI htG⟩)
            ((P₀ n).conjugate.meanDistance ⟨t, (hP₀ n).fully (hGI htG)⟩) < δ * r / 3 := by
          rcases htG with htJ | htK
          · exact huJn ⟨t, hJI htJ⟩ htJ
          · exact huKn ⟨t, hK'I htK⟩ htK
        rw [Real.dist_eq] at hut
        have h1 := (abs_lt.mp hut).2
        have h2 := (abs_le.mp he).2
        linarith
      · change Q.conjugate.meanDistance ⟨(leastSample T (Nseq n) t : ℝ),
            hQ.fully (samplePrefix_subset T (Nseq n) (leastSample T (Nseq n) t).2)⟩ -
          Q.conjugate.meanDistance ⟨(t : ℝ), hQ.fully (hGI htG)⟩ ≤ δ * r
        rw [meanDistance_congr Q hkeq _ (hQ.fully (T k).2)]
        have hq1 : Q.conjugate.meanDistance ⟨(T k : ℝ), hQ.fully (T k).2⟩ = D (T k) := hQm (T k)
        have hq2 : Q.conjugate.meanDistance ⟨(t : ℝ), hQ.fully (hGI htG)⟩ = D ⟨t, hGI htG⟩ :=
          hQm ⟨t, hGI htG⟩
        rw [hq1, hq2]
        linarith)
    (hmeasA.diff hmeasGB).nullMeasurableSet (hI.measurableSet.diff hmeasA).nullMeasurableSet
    hvol D₀ (by linarith)
  exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
    (D'.monoRetained fun t ht => Or.inl (Or.inl ht))

/-- Near a retained supremum, a compact set on which `D` is continuous has values of `D` close
to the value at the supremum; this is vacuous when the set stays away from the supremum. -/
theorem exists_top_continuity_width {I K : Set ℝ} (hbounded : BddAbove I) {D : I → ℝ}
    (hK : IsCompact K) (hKI : K ⊆ I) (hDK : ContinuousOn D {t : I | (t : ℝ) ∈ K})
    (hT : sSup I ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ w > 0, ∀ t (ht : t ∈ K), sSup I - w < t → |D ⟨sSup I, hT⟩ - D ⟨t, hKI ht⟩| < ε := by
  by_cases hTK : sSup I ∈ K
  · obtain ⟨δ₁, hδ₁, h⟩ := Metric.continuousWithinAt_iff.mp (hDK ⟨sSup I, hT⟩ hTK) ε hε
    refine ⟨δ₁, hδ₁, fun t ht hlt => ?_⟩
    have htT : t ≤ sSup I := le_csSup hbounded (hKI ht)
    have hd : dist (⟨t, hKI ht⟩ : I) ⟨sSup I, hT⟩ < δ₁ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    have h' := h (x := ⟨t, hKI ht⟩) ht hd
    rw [Real.dist_eq, abs_sub_comm] at h'
    exact h'
  · obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl _ hTK
    refine ⟨δ₁, hδ₁, fun t ht hlt => absurd ht (hball ?_)⟩
    have htT : t ≤ sSup I := le_csSup hbounded (hKI ht)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith

/-- **One test set, general case.** With the data of
`eventually_fDistanceWithin_le_of_isPrefixExtension_of_le`, and a terminal mass profile
positive on `(0, 1)`, for EVERY compact set `J ⊆ I` on which `D` is continuous the
within-distance retaining `J` in `Ehat n` is eventually at most `ε r`. Near a retained
supremum, new good times are handled by the retained terminal strip, whose width is chosen
from the terminal threshold and from the continuity of `D` on `J` and on one stage. -/
theorem eventually_fDistanceWithin_le_of_isPrefixExtension
    {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hr : 0 < r)
    (hb : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < b a)
    (P₀ : ℕ → MetricFlowPair.{u} I) (Q : MetricFlowPair.{u} I)
    (hP₀ : ∀ n, (P₀ n).CompactnessBounds I H V b r) (hQ : Q.CompactnessBounds I H V b r)
    (D : I → ℝ)
    (hlim : ∀ t : I, Tendsto (fun n => (P₀ n).conjugate.meanDistance ⟨t, (hP₀ n).fully t.2⟩)
      atTop (𝓝 (D t)))
    (hQm : ∀ t : I, Q.conjugate.meanDistance ⟨t, hQ.fully t.2⟩ = D t)
    (hDm : ∀ s t : I, s ≤ t → D s ≤ D t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s)))
    (T : ℕ → I) (hright : ∀ t : I, ∀ ε > 0, ∃ j, t ≤ T j ∧ (T j : ℝ) < t + ε)
    (hdisc : ∀ t : I, ¬ ContinuousAt D t → t ∈ range T)
    (K : ℕ → Set ℝ)
    (hK : ∀ m, IsCompact (K m) ∧ K m ⊆ I ∧ ContinuousOn D {t | (t : ℝ) ∈ K m})
    (hKv : Tendsto (fun m => volume (I \ K m)) atTop (𝓝 0))
    (Nseq : ℕ → ℕ) (hN : Tendsto Nseq atTop atTop)
    (Ehat : ∀ n, BinaryCorrespondence.{u, u} (P₀ n) Q)
    (hE : ∀ᶠ n in atTop,
      IsPrefixExtension (hP₀ n) hQ T (Nseq n) (1 / ((Nseq n : ℝ) + 1)) (Ehat n) ∧
      ∀ j < Nseq n, |(P₀ n).conjugate.meanDistance ⟨T j, (hP₀ n).fully (T j).2⟩ - D (T j)| ≤
        1 / ((Nseq n : ℝ) + 1))
    {J : Set ℝ} (hJ : IsCompact J) (hJI : J ⊆ I) (hDJ : ContinuousOn D {t | (t : ℝ) ∈ J})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (Ehat n).fDistanceWithin false true (P₀ n).conjugate Q.conjugate J ≤
      ENNReal.ofReal (ε * r) := by
  have hIT (t : ℝ) (ht : t ∈ I) : t ≤ sSup I := le_csSup hbounded ht
  obtain ⟨δT, hδT, hsplit⟩ :=
    exists_threshold_for_ambient_comparisons_on_past_window_or_top_strip.{u, u} H V b hb hε
  -- Volume budget: one large compact stage.
  set w := (ε * r) ^ 2 with hw
  have hwpos : 0 < w := by positivity
  obtain ⟨m, hm⟩ : ∃ m, volume (I \ K m) ≤ ENNReal.ofReal (w / 4) :=
    ((hKv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))).exists).imp
      fun _ h => h.le
  obtain ⟨hKm, hKmI, hDKm⟩ := hK m
  set G := J ∪ K m with hGdef
  have hG : IsCompact G := hJ.union hKm
  have hGI : G ⊆ I := union_subset hJI hKmI
  have hvolG : volume (I \ G) ≤ ENNReal.ofReal (w / 4) :=
    (measure_mono (sdiff_subset_sdiff_right subset_union_right)).trans hm
  have hr2 : 0 < r ^ 2 := by positivity
  have hδTr : 0 < δT * r / 6 := by positivity
  -- Every good time is either below a cut `c < sSup I`, or lies in the retained top strip
  -- with `D` close to its value at the supremum.
  obtain ⟨c, hcT, hclass⟩ : ∃ c < sSup I, ∀ t (htG : t ∈ G), t ≤ c ∨
      ∃ hT : sSup I ∈ I, sSup I - t ≤ δT * r ^ 2 ∧
        |D ⟨sSup I, hT⟩ - D ⟨t, hGI htG⟩| < δT * r / 6 := by
    by_cases hT : sSup I ∈ I
    · obtain ⟨wJ, hwJ, hJw⟩ := exists_top_continuity_width hbounded hJ hJI hDJ hT hδTr
      obtain ⟨wK, hwK, hKw⟩ := exists_top_continuity_width hbounded hKm hKmI hDKm hT hδTr
      have hwt0 : 0 < min (δT * r ^ 2) (min wJ wK) := lt_min (by positivity) (lt_min hwJ hwK)
      have h1 := min_le_left (δT * r ^ 2) (min wJ wK)
      have h2 := min_le_right (δT * r ^ 2) (min wJ wK)
      have h3 := min_le_left wJ wK
      have h4 := min_le_right wJ wK
      refine ⟨sSup I - min (δT * r ^ 2) (min wJ wK), by linarith, fun t htG => ?_⟩
      by_cases h : t ≤ sSup I - min (δT * r ^ 2) (min wJ wK)
      · exact Or.inl h
      · have hlt := lt_of_not_ge h
        refine Or.inr ⟨hT, by linarith, ?_⟩
        rcases htG with htJ | htK
        · exact hJw t htJ (by linarith)
        · exact hKw t htK (by linarith)
    · obtain ⟨g, hg, hgG⟩ := (isCompact_setOf_coe_mem hG hGI).exists_normalized_top_gap hr
        (T := sSup I) (fun t _ => lt_of_le_of_ne (hIT t t.2) fun h => hT (h ▸ t.2))
      exact ⟨sSup I - g * r ^ 2, by nlinarith, fun t htG => Or.inl (hgG ⟨t, hGI htG⟩ htG)⟩
  -- Past depth and top gap below the cut.
  obtain ⟨a₀, ha₀⟩ := hG.bddBelow
  set L : NNReal := Real.toNNReal ((sSup I - a₀) / r ^ 2) with hLdef
  have hL (t : ℝ) (ht : t ∈ G) : sSup I - (L : ℝ) * r ^ 2 ≤ t := by
    have h1 : (sSup I - a₀) / r ^ 2 ≤ (L : ℝ) := Real.le_coe_toNNReal _
    have h2 : sSup I - a₀ ≤ (L : ℝ) * r ^ 2 := by
      rwa [div_le_iff₀ hr2] at h1
    linarith [ha₀ ht]
  set gap := (sSup I - c) / (2 * r ^ 2) with hgapdef
  have hgap : 0 < gap := div_pos (by linarith) (by positivity)
  have hgapr : gap * r ^ 2 = (sSup I - c) / 2 := by
    rw [hgapdef]
    field_simp
  obtain ⟨δ, hδ, hδδT, hacc⟩ := hsplit L hgap
  have hδr : δ * r ≤ δT * r := mul_le_mul_of_nonneg_right hδδT hr.le
  set η := min (min (δ * r ^ 2) ((sSup I - c) / 2)) (δ * r / 6) with hηdef
  have hη : 0 < η := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
  have hη1 : η ≤ δ * r ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ (sSup I - c) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ δ * r / 6 := min_le_right _ _
  -- Prescribed forward sampling on the two compact continuity sets.
  have hJ' := isCompact_setOf_coe_mem hJ hJI
  have hK'' := isCompact_setOf_coe_mem hKm hKmI
  have hω : ContinuousAt (fun x : ℝ => Real.sqrt ((H : ℝ) * x)) 0 :=
    (by fun_prop : Continuous fun x : ℝ => Real.sqrt ((H : ℝ) * x)).continuousAt
  have hω0 : Real.sqrt ((H : ℝ) * 0) = 0 := by simp
  have hsJ := hJ'.eventually_prescribed_forward_sampling_abs hDJ hω hω0 hDm T
    (fun t _ => hright t) (fun t _ => hdisc t) hη
  have hsK := hK''.eventually_prescribed_forward_sampling_abs hDKm hω hω0 hDm T
    (fun t _ => hright t) (fun t _ => hdisc t) hη
  -- Uniform convergence of the original means on the two sets.
  have huJ := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_mean_of_compactnessBounds hI hbounded P₀ hP₀ hJ' D hDJ
      (fun t _ => hlim t)) (δ * r / 3) (by positivity)
  have huK := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_mean_of_compactnessBounds hI hbounded P₀ hP₀ hK'' D hDKm
      (fun t _ => hlim t)) (δ * r / 3) (by positivity)
  -- The retained supremum is eventually a prefix sample.
  have htop : ∀ᶠ n in atTop, sSup I ∈ I → sSup I ∈ samplePrefix T (Nseq n) := by
    by_cases hT : sSup I ∈ I
    · obtain ⟨j, hj1, -⟩ := hright ⟨sSup I, hT⟩ 1 one_pos
      have hj : (T j : ℝ) = sSup I := le_antisymm (hIT _ (T j).2) hj1
      filter_upwards [hN.eventually_gt_atTop j] with n hn _
      exact ⟨j, hn, hj⟩
    · exact Eventually.of_forall fun _ h => absurd h hT
  have hsmall : ∀ᶠ n in atTop, 1 / ((Nseq n : ℝ) + 1) ≤ δ * r / 3 := by
    have h0 : Tendsto (fun n => 1 / ((Nseq n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
    exact h0.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hE, hN.eventually hsJ, hN.eventually hsK, huJ, huK, htop, hsmall] with
    n hEn hsJn hsKn huJn huKn htopn hsmalln
  obtain ⟨⟨C, hC, E, hEf, hold, hEhat, hnear, ρ, hρ, ⟨D₀⟩⟩, herr⟩ := hEn
  -- Every good time is sampled forward with small time and mean increments.
  have hsample (t : ℝ) (htG : t ∈ G) : ∃ k < Nseq n, t ≤ T k ∧
      (∀ j < Nseq n, t ≤ T j → (T k : ℝ) ≤ T j) ∧ (T k : ℝ) - t ≤ η ∧
      |D (T k) - D ⟨t, hGI htG⟩| ≤ η := by
    rcases htG with htJ | htK
    · exact hsJn ⟨t, hJI htJ⟩ htJ
    · exact hsKn ⟨t, hKmI htK⟩ htK
  have hGA : G ⊆ sampleHull T (Nseq n) := by
    intro t htG
    obtain ⟨k, hk, htk, -⟩ := hsample t htG
    exact ⟨hGI htG, k, hk, htk⟩
  have hsel (t : sampleHull T (Nseq n)) (htG : (t : ℝ) ∈ G) : ∃ k < Nseq n,
      (leastSample T (Nseq n) t : ℝ) = T k ∧ (t : ℝ) ≤ T k ∧ (T k : ℝ) - t ≤ η ∧
        |D (T k) - D ⟨t, hGI htG⟩| ≤ η := by
    obtain ⟨k, hk, htk, hmin, htime, hmean⟩ := hsample t htG
    exact ⟨k, hk, leastSample_eq T (Nseq n) t hk htk hmin, htk, htime, hmean⟩
  have hunif (t : ℝ) (htG : t ∈ G) : |D ⟨t, hGI htG⟩ -
      (P₀ n).conjugate.meanDistance ⟨t, (hP₀ n).fully (hGI htG)⟩| < δ * r / 3 := by
    rcases htG with htJ | htK
    · exact huJn ⟨t, hJI htJ⟩ htJ
    · exact huKn ⟨t, hKmI htK⟩ htK
  have hPQ := binaryFamily_compactnessBounds (hP₀ n) hQ
  have hmeasA : MeasurableSet (sampleHull T (Nseq n)) := by
    rw [sampleHull_eq]
    exact hI.measurableSet.inter
      (MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_Iic)
  have hmeasGB : MeasurableSet (G ∪ samplePrefix T (Nseq n)) :=
    hG.isClosed.measurableSet.union (samplePrefix_finite T (Nseq n)).measurableSet
  have hvol : volume (I \ sampleHull T (Nseq n)) +
      volume (sampleHull T (Nseq n) \ (G ∪ samplePrefix T (Nseq n))) ≤
      ENNReal.ofReal ((ε * r) ^ 2) := by
    have h1 : volume (I \ sampleHull T (Nseq n)) ≤ volume (I \ G) :=
      measure_mono (sdiff_subset_sdiff_right hGA)
    have h2 : volume (sampleHull T (Nseq n) \ (G ∪ samplePrefix T (Nseq n))) ≤
        volume (I \ G) :=
      measure_mono fun t ht => ⟨(sampleHull_subset T (Nseq n)) ht.1, fun h => ht.2 (Or.inl h)⟩
    calc _ ≤ ENNReal.ofReal (w / 4) + ENNReal.ofReal (w / 4) :=
          add_le_add (h1.trans hvolG) (h2.trans hvolG)
      _ = ENNReal.ofReal (w / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal w := ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨D', -⟩ := hacc hI hbounded hr (binaryFamily (P₀ n) Q) hPQ
    (sampleHull_subset T (Nseq n)) (samplePrefix_subset_sampleHull T (Nseq n)) hGA C hC E hEf hold
    (Ehat n) hEhat (leastSample T (Nseq n)) (leastSample_mono T (Nseq n))
    (le_leastSample T (Nseq n)) (fun t ht => leastSample_of_mem T (Nseq n) t ht) hnear
    (fun t htG htB => by
      obtain ⟨k, hk, hkeq, htk, htime, hDk⟩ := hsel t htG
      have hDk' := abs_le.mp hDk
      rcases hclass t htG with hle | ⟨hT, hTt, hDT⟩
      · -- Window branch.
        left
        refine ⟨by rw [hkeq]; exact htime.trans hη1, ⟨?_, ?_⟩, fun i => ?_⟩
        · rw [hkeq]
          linarith [hL t htG]
        · rw [hkeq]
          linarith
        · cases i
          · change (P₀ n).conjugate.meanDistance ⟨(leastSample T (Nseq n) t : ℝ),
                (hP₀ n).fully (samplePrefix_subset T (Nseq n) (leastSample T (Nseq n) t).2)⟩ -
              (P₀ n).conjugate.meanDistance ⟨(t : ℝ), (hP₀ n).fully (hGI htG)⟩ ≤ δ * r
            rw [meanDistance_congr (P₀ n) hkeq _ ((hP₀ n).fully (T k).2)]
            have he := (abs_le.mp (herr k hk)).2
            have hu := (abs_lt.mp (hunif t htG)).2
            linarith
          · change Q.conjugate.meanDistance ⟨(leastSample T (Nseq n) t : ℝ),
                hQ.fully (samplePrefix_subset T (Nseq n) (leastSample T (Nseq n) t).2)⟩ -
              Q.conjugate.meanDistance ⟨(t : ℝ), hQ.fully (hGI htG)⟩ ≤ δ * r
            rw [meanDistance_congr Q hkeq _ (hQ.fully (T k).2)]
            have hq1 : Q.conjugate.meanDistance ⟨(T k : ℝ), hQ.fully (T k).2⟩ = D (T k) :=
              hQm (T k)
            have hq2 : Q.conjugate.meanDistance ⟨(t : ℝ), hQ.fully (hGI htG)⟩ =
                D ⟨t, hGI htG⟩ := hQm ⟨t, hGI htG⟩
            rw [hq1, hq2]
            linarith
      · -- Retained terminal strip branch.
        right
        obtain ⟨j₀, hj₀, hj₀T⟩ := mem_samplePrefix.mp (htopn hT)
        have hDj : D (T j₀) = D ⟨sSup I, hT⟩ := congrArg D (Subtype.ext hj₀T)
        have hDT' := abs_lt.mp hDT
        refine ⟨hT, hTt, fun i => ?_⟩
        cases i
        · change (P₀ n).conjugate.meanDistance ⟨sSup I, (hP₀ n).fully hT⟩ -
              (P₀ n).conjugate.meanDistance ⟨(t : ℝ), (hP₀ n).fully (hGI htG)⟩ ≤ δT * r ∧
            (P₀ n).conjugate.meanDistance ⟨sSup I, (hP₀ n).fully hT⟩ -
              (P₀ n).conjugate.meanDistance ⟨(leastSample T (Nseq n) t : ℝ),
                (hP₀ n).fully (samplePrefix_subset T (Nseq n) (leastSample T (Nseq n) t).2)⟩ ≤
              δT * r
          rw [meanDistance_congr (P₀ n) hj₀T.symm _ ((hP₀ n).fully (T j₀).2),
            meanDistance_congr (P₀ n) hkeq _ ((hP₀ n).fully (T k).2)]
          have he₀ := (abs_le.mp (herr j₀ hj₀)).2
          have he := (abs_le.mp (herr k hk)).1
          have hu := (abs_lt.mp (hunif t htG)).2
          constructor
          · linarith
          · linarith
        · change Q.conjugate.meanDistance ⟨sSup I, hQ.fully hT⟩ -
              Q.conjugate.meanDistance ⟨(t : ℝ), hQ.fully (hGI htG)⟩ ≤ δT * r ∧
            Q.conjugate.meanDistance ⟨sSup I, hQ.fully hT⟩ -
              Q.conjugate.meanDistance ⟨(leastSample T (Nseq n) t : ℝ),
                hQ.fully (samplePrefix_subset T (Nseq n) (leastSample T (Nseq n) t).2)⟩ ≤
              δT * r
          rw [meanDistance_congr Q hkeq _ (hQ.fully (T k).2)]
          have hq0 : Q.conjugate.meanDistance ⟨sSup I, hQ.fully hT⟩ = D ⟨sSup I, hT⟩ :=
            hQm ⟨sSup I, hT⟩
          have hq1 : Q.conjugate.meanDistance ⟨(T k : ℝ), hQ.fully (T k).2⟩ = D (T k) :=
            hQm (T k)
          have hq2 : Q.conjugate.meanDistance ⟨(t : ℝ), hQ.fully (hGI htG)⟩ =
              D ⟨t, hGI htG⟩ := hQm ⟨t, hGI htG⟩
          rw [hq0, hq1, hq2]
          constructor
          · linarith
          · linarith)
    (hmeasA.diff hmeasGB).nullMeasurableSet (hI.measurableSet.diff hmeasA).nullMeasurableSet
    hvol D₀ (by linarith)
  exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
    (D'.monoRetained fun t ht => Or.inl (Or.inl ht))

/-- **One sampler for every test set.** On a nonempty interval, a countable set of times
containing every rational time and the retained supremum is the range of ONE sequence of
times, and that sequence is right-dense at every time of the interval. -/
theorem exists_sampler_of_countable {I S : Set ℝ} (hI : OrdConnected I) (hne : I.Nonempty)
    (hS : S.Countable) (hSI : S ⊆ I) (hrat : I ∩ range ((↑) : ℚ → ℝ) ⊆ S)
    (htop : I ∩ {sSup I} ⊆ S) :
    ∃ T : ℕ → I, (∀ j, (T j : ℝ) ∈ S) ∧ (∀ x ∈ S, ∃ j, (T j : ℝ) = x) ∧
      ∀ t : I, ∀ ε > 0, ∃ j, t ≤ T j ∧ (T j : ℝ) < t + ε := by
  have hdense (t : I) {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ S, (t : ℝ) ≤ x ∧ x < t + ε := by
    rcases hI.eq_sSup_or_exists_rat_btwn t.2 hε with h | ⟨q, hqI, htq, hq⟩
    · exact ⟨t, htop ⟨t.2, h⟩, le_rfl, by linarith⟩
    · exact ⟨q, hrat ⟨hqI, q, rfl⟩, htq.le, hq⟩
  let S' : Set I := {t | (t : ℝ) ∈ S}
  have hS' : S'.Countable := hS.preimage Subtype.val_injective
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨x₀, hx₀, -⟩ := hdense ⟨t₀, ht₀⟩ one_pos
  obtain ⟨T, hT⟩ := hS'.exists_eq_range ⟨⟨x₀, hSI hx₀⟩, hx₀⟩
  have hmem (x : ℝ) (hx : x ∈ S) : ∃ j, (T j : ℝ) = x := by
    obtain ⟨j, hj⟩ := (show (⟨x, hSI hx⟩ : I) ∈ range T from hT ▸ hx)
    exact ⟨j, congrArg Subtype.val hj⟩
  refine ⟨T, fun j => (show T j ∈ S' from hT ▸ mem_range_self j), hmem, fun t ε hε => ?_⟩
  obtain ⟨x, hx, htx, hxε⟩ := hdense t hε
  obtain ⟨j, hj⟩ := hmem x hx
  exact ⟨j, show (t : ℝ) ≤ T j from hj ▸ htx, hj ▸ hxε⟩

/-- **ONE glued correspondence of prefix extensions.** Let the original pairs converge, in the
intrinsic distance, to an actual limit `Q` with `Q.times = I` on every stage of an increasing
family `K` whose union retains the supremum when it is an interval time, every rational time
and every discontinuity of the pointwise limit `D` of the original means. Then there are ONE
sampler, right-dense and passing through every discontinuity of `D`; prefix lengths tending to
infinity; for each index ONE binary correspondence, eventually a prefix extension with old radius
and prefix mean errors at most `1 / (N + 1)`; and ONE complete separable correspondence of the
whole family, embedding every original domain and all of `I` for the limit, whose
within-distances are at most those of the binary correspondences for EVERY retained set. -/
theorem exists_prefix_extensions_of_stage_limits
    {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hne : I.Nonempty)
    (P₀ : ℕ → MetricFlowPair.{u} I) (Q : MetricFlowPair.{u} I)
    (hP₀ : ∀ n, (P₀ n).CompactnessBounds I H V b r) (hQ : Q.CompactnessBounds I H V b r)
    (hQt : Q.times = I) (D : I → ℝ)
    (hlim : ∀ t : I, Tendsto (fun n => (P₀ n).conjugate.meanDistance ⟨t, (hP₀ n).fully t.2⟩)
      atTop (𝓝 (D t)))
    (hDc : {t | ¬ ContinuousAt D t}.Countable)
    (K : ℕ → Set ℝ) (hKmono : Monotone K)
    (hret : (I ∩ {sSup I}) ∪ (I ∩ range ((↑) : ℚ → ℝ)) ∪
      ((↑) '' {t | ¬ ContinuousAt D t}) ⊆ ⋃ k, K k)
    (hconv : ∀ k, Tendsto (fun n => fDistance (P₀ n) Q (K k)) atTop (𝓝 0)) :
    ∃ T : ℕ → I, (∀ t : I, ∀ ε > 0, ∃ j, t ≤ T j ∧ (T j : ℝ) < t + ε) ∧
      (∀ t : I, ¬ ContinuousAt D t → t ∈ range T) ∧
      ∃ Nseq : ℕ → ℕ, Tendsto Nseq atTop atTop ∧
      ∃ Ehat : ∀ n, BinaryCorrespondence.{u, u} (P₀ n) Q,
        (∀ᶠ n in atTop,
          IsPrefixExtension (hP₀ n) hQ T (Nseq n) (1 / ((Nseq n : ℝ) + 1)) (Ehat n) ∧
          ∀ j < Nseq n, |(P₀ n).conjugate.meanDistance ⟨T j, (hP₀ n).fully (T j).2⟩ - D (T j)| ≤
            1 / ((Nseq n : ℝ) + 1)) ∧
      ∃ C : MetricFlow.Correspondence.{u, u} (fun o => (sequenceFamily P₀ Q o).flow) I,
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        (∀ n, C.times (some n) = (P₀ n).times) ∧ C.times none = I ∧
        ∀ n (J : Set ℝ), C.fDistanceWithin (some n) none (P₀ n).conjugate Q.conjugate J ≤
          (Ehat n).fDistanceWithin false true (P₀ n).conjugate Q.conjugate J := by
  -- ONE sampler through the retained countable set.
  let S' : Set ℝ := (I ∩ {sSup I}) ∪ (I ∩ range ((↑) : ℚ → ℝ)) ∪
    ((↑) '' {t | ¬ ContinuousAt D t})
  have hS' : S'.Countable :=
    ((((countable_singleton _).mono inter_subset_right).union
      ((countable_range _).mono inter_subset_right))).union (hDc.image _)
  have hS'I : S' ⊆ I := union_subset (union_subset inter_subset_left inter_subset_left)
    (by rintro _ ⟨t, -, rfl⟩; exact t.2)
  obtain ⟨T, hTS, hTmem, hright⟩ := exists_sampler_of_countable hI hne hS' hS'I
    (fun _ h => Or.inl (Or.inr h)) (fun _ h => Or.inl (Or.inl h))
  have hdisc (t : I) (ht : ¬ ContinuousAt D t) : t ∈ range T := by
    obtain ⟨j, hj⟩ := hTmem t (Or.inr ⟨t, ht, rfl⟩)
    exact ⟨j, Subtype.ext hj⟩
  -- Each prefix lies in one stage, so the original pairs converge on it.
  have hstage (N : ℕ) : ∃ k, samplePrefix T N ⊆ K k := by
    have hfin : ∀ j ∈ Finset.range N, ∃ k, (T j : ℝ) ∈ K k :=
      fun j _ => mem_iUnion.mp (hret (hTS j))
    choose! kj hkj using hfin
    refine ⟨(Finset.range N).sup kj, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    have hjN : j ∈ Finset.range N := Finset.mem_range.mpr hj
    exact hKmono (Finset.le_sup hjN) (hkj j hjN)
  have hfd (N : ℕ) : Tendsto (fun n => fDistance (P₀ n) Q (samplePrefix T N)) atTop (𝓝 0) := by
    obtain ⟨k, hk⟩ := hstage N
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv k)
      (fun _ => bot_le) (fun n => fDistance_mono_retained _ _ hk)
  -- For each prefix length, eventually: a near-optimal old comparison and small mean errors.
  let p : ℕ → ℕ → Prop := fun N n =>
    (∃ C' : BinaryCorrespondence.{u, u} (P₀ n) Q, ∃ ρ : ℝ, ρ < 1 / ((N : ℝ) + 1) ∧
      Nonempty (C'.AdmissibleComparison false true (P₀ n).conjugate Q.conjugate
        (samplePrefix T N) ρ)) ∧
    ∀ j < N, |(P₀ n).conjugate.meanDistance ⟨T j, (hP₀ n).fully (T j).2⟩ - D (T j)| ≤
      1 / ((N : ℝ) + 1)
  have hp (N : ℕ) : ∀ᶠ n in atTop, p N n := by
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ n in atTop,
        fDistance (P₀ n) Q (samplePrefix T N) < ENNReal.ofReal (1 / ((N : ℝ) + 1)) :=
      (hfd N).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hpos))
    have h2 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range N,
        |(P₀ n).conjugate.meanDistance ⟨T j, (hP₀ n).fully (T j).2⟩ - D (T j)| ≤
          1 / ((N : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro j _
      filter_upwards [(Metric.tendsto_nhds.mp (hlim (T j))) _ hpos] with n hn
      rw [Real.dist_eq] at hn
      exact hn.le
    filter_upwards [h1, h2] with n hn1 hn2
    obtain ⟨C', ρ, hD, hρ⟩ := (fDistance_lt_iff_comparison _ _ _).mp hn1
    exact ⟨⟨C', ρ, (ENNReal.ofReal_lt_ofReal_iff hpos).mp hρ, hD⟩,
      fun j hj => hn2 j (Finset.mem_range.mpr hj)⟩
  obtain ⟨Nseq, hN, hpN⟩ := Filter.exists_diagonal_eventually hp
  -- ONE prefix extension for each index, before every test set and accuracy.
  have hEx (n : ℕ) : ∃ Ehat : BinaryCorrespondence.{u, u} (P₀ n) Q, p (Nseq n) n →
      IsPrefixExtension (hP₀ n) hQ T (Nseq n) (1 / ((Nseq n : ℝ) + 1)) Ehat := by
    by_cases h : p (Nseq n) n
    · obtain ⟨⟨C', ρ, hρ, ⟨D₀⟩⟩, -⟩ := h
      obtain ⟨Ehat, hEhat⟩ := exists_isPrefixExtension (hP₀ n) hQ T (Nseq n) hρ C' D₀
      exact ⟨Ehat, fun _ => hEhat⟩
    · exact ⟨BinaryCorrespondence.disjoint _ _, fun h' => absurd h' h⟩
  choose Ehat hEhat using hEx
  -- ONE glued correspondence.
  obtain ⟨C, hCc, hCs, hCt, hCn, hCle⟩ :=
    exists_complete_full_correspondence_of_star_family P₀ Q Ehat
  exact ⟨T, hright, hdisc, Nseq, hN, Ehat, hpN.mono fun n hn => ⟨hEhat n hn, hn.2⟩, C, hCc, hCs,
    hCt, hCn.trans hQt, hCle⟩

/-- Definition 6.1 convergence over the common ambient interval follows from eventual
within-distance bounds `ε r` for every `ε > 0`. -/
theorem convergesWithin_of_forall_eventually_le {A J : Set ℝ}
    {P₀ : ℕ → MetricFlowPair.{u} A} {Q : MetricFlowPair.{u} A}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (sequenceFamily P₀ Q o).flow) A} {r : ℝ}
    (hr : 0 < r)
    (h : ∀ ε > 0, ∀ᶠ n in atTop,
      C.fDistanceWithin (some n) none (P₀ n).conjugate Q.conjugate J ≤ ENNReal.ofReal (ε * r)) :
    ConvergesWithin (sequenceFamily P₀ Q) C J := by
  rw [convergesWithin_iff]
  refine ⟨by rw [sdiff_self, measure_empty], ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  obtain ⟨x, -, hxpos, hxε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε'
  have hx : 0 < x := ENNReal.ofReal_pos.mp hxpos
  filter_upwards [h (x / r) (div_pos hx hr)] with n hn
  calc _ ≤ ENNReal.ofReal (x / r * r) := hn
    _ = ENNReal.ofReal x := by rw [div_mul_cancel₀ _ hr.ne']
    _ ≤ ε' := hxε.le

/-- **Journal Theorem 7.7 core on a fixed finite interval, test sets with isolated top.**
Under the hypotheses of the all-times limit theorem, the SAME subsequence, limit mean, compact
stages and actual limit pair admit ONE complete separable correspondence, constructed before
every test set, which realizes Definition 6.1 convergence retaining EVERY compact set `J ⊆ I`
on which `D` is continuous and which lies below some `c < sSup I` apart from possibly
`sSup I` itself. In particular convergence is time-wise at every time of `I`, including the
retained supremum and every discontinuity time of `D`, and `J = ∅` gives normal convergence. -/
theorem exists_timewise_limit_of_full_bounds_of_le
    {I S : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞)
    (hS : S.Countable) (hSI : S ⊆ I) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : I → ℝ,
      (∀ t : I, Tendsto (fun n => (P (φ n)).conjugate.meanDistance
        ⟨t, (hP (φ n)).fully t.2⟩) atTop (𝓝 (D t))) ∧
      (∀ t, 0 ≤ D t ∧ D t ≤ Real.sqrt ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) ∧
      (∀ s t : I, s ≤ t → D s ≤ D t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) ∧
      {t | ¬ ContinuousAt D t}.Countable ∧
      ∃ K : ℕ → Set ℝ, Monotone K ∧
        (∀ n, IsCompact (K n) ∧ K n ⊆ I ∧ ContinuousOn D {t | (t : ℝ) ∈ K n}) ∧
        Tendsto (fun n => volume (I \ K n)) atTop (𝓝 0) ∧
        S ∪ (I ∩ {sSup I}) ∪ (I ∩ range ((↑) : ℚ → ℝ)) ∪
          ((↑) '' {t | ¬ ContinuousAt D t}) ⊆ ⋃ k, K k ∧
        I ⊆ rightLimitClosure (⋃ k, K k) ∧
        ∃ Q : MetricFlowPair.{u} I, Q.times = I ∧ Q.CompactnessBounds I H V b r ∧
          (∀ t, Q.conjugate.variance t ≤
            ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) ∧
          (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
          (∀ t : Q.times, Q.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, Q.subset t.2⟩) ∧
          ∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (sequenceFamily (P ∘ φ) Q o).flow) I,
            (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
            (∀ n, C.times (some n) = (P (φ n)).times) ∧ C.times none = I ∧
            ∀ J : Set ℝ, IsCompact J → J ⊆ I → ContinuousOn D {t | (t : ℝ) ∈ J} →
              (∃ c < sSup I, J ⊆ Iic c ∪ {sSup I}) →
              ConvergesWithin (sequenceFamily (P ∘ φ) Q) C J := by
  obtain ⟨φ, hφ, D, hlim, hDb, hDm, hDc, K, hKmono, hK, hKv, hret, hIC, Q, hQ, hQb, hQv, hQm,
      hQc, C₀, hC₀c, hC₀s, hC₀t, hC₀n, hconv₀⟩ :=
    exists_alltime_subsequence_limit_with_mean_of_full_bounds hI hbounded hvol hS hSI hr hb P hP
  refine ⟨φ, hφ, D, hlim, hDb, hDm, hDc, K, hKmono, hK, hKv, hret, hIC, Q, hQ, hQb, hQv, hQm,
    hQc, ?_⟩
  rcases I.eq_empty_or_nonempty with hIe | hne
  · -- The empty interval: every test set is the first (empty) stage.
    refine ⟨C₀, hC₀c, hC₀s, hC₀t, hC₀n, fun J _ hJI _ _ => ?_⟩
    have hJ : J = K 0 := by
      rw [subset_empty_iff.mp (hJI.trans hIe.subset),
        subset_empty_iff.mp ((hK 0).2.1.trans hIe.subset)]
    exact hJ ▸ hconv₀ 0
  obtain ⟨T, hright, hdisc, Nseq, hN, Ehat, hE, C, hCc, hCs, hCt, hCn, hCle⟩ :=
    exists_prefix_extensions_of_stage_limits hI hne (P ∘ φ) Q (fun n => hP (φ n)) hQb hQ D hlim
      hDc K hKmono (fun _ hx => hret (by
        rcases hx with (h | h) | h
        exacts [Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]))
      (fun k => (hconv₀ k).tendsto_fDistance)
  refine ⟨C, hCc, hCs, hCt, hCn, fun J hJ hJI hDJ ⟨c, hc, hJc⟩ =>
    convergesWithin_of_forall_eventually_le hr fun ε hε => ?_⟩
  filter_upwards [eventually_fDistanceWithin_le_of_isPrefixExtension_of_le hI hbounded hr
    (P ∘ φ) Q (fun n => hP (φ n)) hQb D hlim (fun t => hQm ⟨t, hQb.fully t.2⟩) hDm T hright
    hdisc K hK hKv Nseq hN Ehat hE hJ hJI hDJ hc hJc hε] with n hn
  exact (hCle n J).trans hn

/-- **Journal Theorem 7.7 core on a fixed finite interval.** Let `I` be an interval bounded
above with finite volume and let `P n` be the ORIGINAL actual pairs, fully defined on `I`, with
the exact Definition 7.1 bounds. The SAME subsequence, pointwise limit mean `D`, compact
stages and actual limit pair `Q` (with `Q.times = I` and mean exactly `D`) as in the all-times
limit theorem admit ONE complete separable correspondence, constructed before every test set,
which realizes Definition 6.1 convergence retaining EVERY compact set `J ⊆ I` on which `D` is
continuous. In particular (`J = {t}`) convergence is time-wise at EVERY time of `I`, including
every discontinuity time of `D` and a retained supremum, and (`J = ∅`) it is normal. -/
theorem exists_timewise_limit_of_full_bounds
    {I S : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞)
    (hS : S.Countable) (hSI : S ⊆ I) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : I → ℝ,
      (∀ t : I, Tendsto (fun n => (P (φ n)).conjugate.meanDistance
        ⟨t, (hP (φ n)).fully t.2⟩) atTop (𝓝 (D t))) ∧
      (∀ t, 0 ≤ D t ∧ D t ≤ Real.sqrt ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) ∧
      (∀ s t : I, s ≤ t → D s ≤ D t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) ∧
      {t | ¬ ContinuousAt D t}.Countable ∧
      ∃ K : ℕ → Set ℝ, Monotone K ∧
        (∀ n, IsCompact (K n) ∧ K n ⊆ I ∧ ContinuousOn D {t | (t : ℝ) ∈ K n}) ∧
        Tendsto (fun n => volume (I \ K n)) atTop (𝓝 0) ∧
        S ∪ (I ∩ {sSup I}) ∪ (I ∩ range ((↑) : ℚ → ℝ)) ∪
          ((↑) '' {t | ¬ ContinuousAt D t}) ⊆ ⋃ k, K k ∧
        I ⊆ rightLimitClosure (⋃ k, K k) ∧
        ∃ Q : MetricFlowPair.{u} I, Q.times = I ∧ Q.CompactnessBounds I H V b r ∧
          (∀ t, Q.conjugate.variance t ≤
            ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) ∧
          (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
          (∀ t : Q.times, Q.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, Q.subset t.2⟩) ∧
          ∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (sequenceFamily (P ∘ φ) Q o).flow) I,
            (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
            (∀ n, C.times (some n) = (P (φ n)).times) ∧ C.times none = I ∧
            ∀ J : Set ℝ, IsCompact J → J ⊆ I → ContinuousOn D {t | (t : ℝ) ∈ J} →
              ConvergesWithin (sequenceFamily (P ∘ φ) Q) C J := by
  obtain ⟨φ, hφ, D, hlim, hDb, hDm, hDc, K, hKmono, hK, hKv, hret, hIC, Q, hQ, hQb, hQv, hQm,
      hQc, C₀, hC₀c, hC₀s, hC₀t, hC₀n, hconv₀⟩ :=
    exists_alltime_subsequence_limit_with_mean_of_full_bounds hI hbounded hvol hS hSI hr hb P hP
  refine ⟨φ, hφ, D, hlim, hDb, hDm, hDc, K, hKmono, hK, hKv, hret, hIC, Q, hQ, hQb, hQv, hQm,
    hQc, ?_⟩
  rcases I.eq_empty_or_nonempty with hIe | hne
  · -- The empty interval: every test set is the first (empty) stage.
    refine ⟨C₀, hC₀c, hC₀s, hC₀t, hC₀n, fun J _ hJI _ => ?_⟩
    have hJ : J = K 0 := by
      rw [subset_empty_iff.mp (hJI.trans hIe.subset),
        subset_empty_iff.mp ((hK 0).2.1.trans hIe.subset)]
    exact hJ ▸ hconv₀ 0
  obtain ⟨T, hright, hdisc, Nseq, hN, Ehat, hE, C, hCc, hCs, hCt, hCn, hCle⟩ :=
    exists_prefix_extensions_of_stage_limits hI hne (P ∘ φ) Q (fun n => hP (φ n)) hQb hQ D hlim
      hDc K hKmono (fun _ hx => hret (by
        rcases hx with (h | h) | h
        exacts [Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]))
      (fun k => (hconv₀ k).tendsto_fDistance)
  refine ⟨C, hCc, hCs, hCt, hCn, fun J hJ hJI hDJ =>
    convergesWithin_of_forall_eventually_le hr fun ε hε => ?_⟩
  filter_upwards [eventually_fDistanceWithin_le_of_isPrefixExtension hI hbounded hr
    (fun a ha => hb a ⟨ha.1, ha.2.le⟩) (P ∘ φ) Q (fun n => hP (φ n)) hQb D hlim
    (fun t => hQm ⟨t, hQb.fully t.2⟩) hDm T hright hdisc K hK hKv Nseq hN Ehat hE hJ hJI hDJ
    hε] with n hn
  exact (hCle n J).trans hn

end Bamler.MetricFlowPair
