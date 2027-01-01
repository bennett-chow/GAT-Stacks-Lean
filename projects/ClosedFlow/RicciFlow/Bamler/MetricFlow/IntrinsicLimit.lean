/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Intrinsic
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactness
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessBallMass
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems
import RicciFlow.Bamler.MetricFlow.PointRepresentationStrict
import RicciFlow.Bamler.MetricFlow.ConjugateFlowTimewise
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact
import RicciFlow.Bamler.MetricFlow.PairTimewiseUniqueness
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric

/-!
# Almost always intrinsic limits

Bamler, *Compactness theory of the space of super Ricci flows*, Invent. Math. 233 (2023),
Theorem 8.3, p. 1237 (arXiv 2008.09298v2, `Thm_intrinsic_limit`), with the proof on pp. 1238–1239.

* `MetricFlowPair.ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic`: **journal Theorem 8.3 as
  printed.** If metric flow pairs over an interval limit domain converge within a correspondence on
  compact time-intervals, all flows `𝒳ⁱ`, `i ∈ ℕ ∪ {∞}`, being `H`-concentrated, and every source
  flow is almost always intrinsic, then the limit flow is almost always intrinsic.
* `MetricFlowPair.ConvergesWithinOnCompacts.isIntrinsicAt_of_good`: the pointwise core. After the
  time-wise subsequence of journal Lemma 6.3, the limit is intrinsic at every time of the limit
  pair where it is future continuous, the convergence is time-wise, and a later time exists.
* `MetricFlowPair.ConvergesWithinOnCompacts.exists_wassersteinOnePrimal_kernel_le`: the limit
  step: midpoints of strictly converging source points at an intrinsic later time `t'` have
  backward kernels converging (journal Theorem 6.20, in its ball-mass form) to a limit conjugate
  heat flow of variance at most `H (t' - ·)`, whose point of small variance at `t` is an
  approximate midpoint.
* `MetricFlow.Correspondence.eventually_le_measure_ball_of_dist_le`: the ball-mass bound of the
  midpoints, from strict convergence and full support (the moving-ball portmanteau bound).
* The repository's first forms, with an added moment hypothesis `hmom` (see below), are thin
  corollaries, all deprecated: `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_hmom`,
  `ConvergesWithinOnCompacts.isIntrinsicAt_of_good_of_hmom` and
  `ConvergesWithinOnCompacts.exists_wassersteinOnePrimal_kernel_le_of_hmom` (formerly the
  unprimed names).
* The primed names `ConvergesWithinOnCompacts.isIntrinsicAt_of_good'` and
  `ConvergesWithinOnCompacts.exists_wassersteinOnePrimal_kernel_le'`, under which the forms
  without `hmom` were introduced, are deprecated aliases of the unprimed names.

The proof follows the journal: exceptional null sets (non-intrinsic source times, non-time-wise
times, missing limit times), journal Proposition 4.14 in the limit at a future continuous time
(repository form `exists_two_point_approximations_of_futureContinuous_of_terminal`), strictly
converging points at `t'` (`Correspondence.exists_tendsto_embedding_of_strictlyConvergesWithin`),
journal Theorem 6.13 for their kernels (`ConvergesWithinOnCompacts.pointConvergesWithin`), journal
Theorem 6.20 for the kernels of the midpoints
(`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_of_mem_times_of_ballMass`), and the
ambient `W₁` triangle inequality. The countable set of times of time discontinuity is the
repository form of journal Corollary 4.11 (`MetricFlowPair.countable_not_isTimeContinuousAt`).

## Reading of the statement and deviations

* **Concentration of the limit.** The printed sentence "Suppose that the flows `𝒳ⁱ` are
  `H`-concentrated for some uniform `H < ∞`" has no index qualifier, while the sequence is
  declared for `i ∈ ℕ ∪ {∞}` and only the intrinsic hypothesis says "for all `i ∈ ℕ`"; §9.4
  states the same hypothesis explicitly for `i ∈ ℕ ∪ {∞}`. The hypothesis `hH` is stated for every
  `i ∈ ℕ ∪ {∞}`, the limit included, as the faithful reading (independent verifier V-9). The
  proof uses it in Corollary 4.11, Proposition 4.14 and Theorem 6.20.
* **No moment hypothesis.** The proof applies journal Theorem 6.20 to the midpoints `yᵢ`;
  Theorem 6.20 assumes `d_{W₁}(δ_{yᵢ}, μⁱ_{t'}) ≤ D` uniformly, which the printed proof does not
  verify and which fails for every point when `μ^∞_{t'}` has infinite first moment (metric flow
  pairs allow this: journal Definition 5.1 imposes no moment condition). The repository's first
  form therefore added the hypothesis `hmom` (finite first moment at almost every time). It is
  not needed: Theorem 6.20 uses its bound only through Markov's inequality, to get
  `μⁱ_{tᵢ}(B(xᵢ, 2D)) ≥ 1/2`, and any uniform bound `μⁱ_{tᵢ}(B(xᵢ, R)) ≥ c > 0` serves
  (`KernelFlowCompactnessBallMass`). For the midpoints such a bound holds without moments: the
  distinguished probabilities converge strictly at `t'`, so by the portmanteau bound the mass of
  the balls `B(x'_{1,i}, 2)` around the strictly converging points `x'_{1,i} → x'_1` eventually
  exceeds a fixed value `c` below the mass of `B(x'_1, 1)` in the limit, which is positive by full
  support; and `B(x'_{1,i}, 2) ⊆ B(yᵢ, R)` since the distances `d(yᵢ, x'_{1,i})` are bounded.
* The intervals: the limit domain `I^∞` is an interval (`hI`), as in the journal's standing
  convention for convergence on compact time-intervals.
* Proof typos of the printed text, not reproduced: the inclusions for `E₁` and `E₂` are reversed
  (`I^{′,i} ⊂ I^i ∖ E₁` should read `I^i ∖ E₁ ⊂ I^{′,i}`, and `I^{′,∞} ⊂ I^∞ ∖ E₂` should read
  `I^∞ ∖ E₂ ⊂ I^{′,∞}`), and the convergence referred to as "(6.3)" in the time-wise step is the
  convergence (8.2) of the hypothesis.

The variant assuming concentration of the source flows only, and deriving it for the limit on a
conull set of times when the ambient slices are separable, is
`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable` (module
`IntrinsicLimitConcentration`).
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v

namespace Bamler.MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- Convergence of conjugate heat flows on compact time-intervals, at a retained time of the
limit truncation: the time is embedded for the limit, eventually embedded for the sources, and
the ambient transport distance of the embedded probabilities there tends to zero. -/
theorem ConjugateFlowConvergesWithinOnCompacts.exists_tendsto_at {C : Correspondence.{u, v} F A}
    {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
    {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {J : Set ℝ}
    (h : ConjugateFlowConvergesWithinOnCompacts C S hS μ J) {t : ℝ} (htJ : t ∈ J)
    (ht₀ : t ∈ S none) :
    ∃ hC : t ∈ C.times none, (∀ᶠ n in atTop, t ∈ S (some n) ∧ t ∈ C.times (some n)) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t ∈ S (some n)) (hc : t ∈ C.times (some n)),
        wassersteinOnePrimal (((μ (some n)).probability ⟨t, hn⟩).map
            (C.embedding (some n) ⟨t, hc⟩))
          (((μ none).probability ⟨t, ht₀⟩).map (C.embedding none ⟨t, hC⟩)) ≤ ε := by
  have hwin : Icc t t ⊆ S none := by
    rw [Icc_self]
    exact singleton_subset_iff.2 ht₀
  obtain ⟨hev, hW⟩ := (h t t hwin).eventually_wassersteinOnePrimal_le
    (show t ∈ J ∩ Icc t t from ⟨htJ, le_rfl, le_rfl⟩)
  obtain ⟨n₀, hn₀⟩ := hev.exists
  have hC : t ∈ C.times none := hn₀.2.2.1
  refine ⟨hC, hev.mono fun n hn => ⟨hn.1, hn.2.1.1⟩, fun ε hε => ?_⟩
  filter_upwards [hW ε hε] with n hn hs hc
  exact hn hs ht₀ ⟨⟨hc, C.subset_ambient _ hc, le_rfl, le_rfl⟩,
    ⟨hC, C.subset_ambient _ hC, le_rfl, le_rfl⟩⟩

end Bamler.MetricFlow.Correspondence

namespace MeasureTheory.ProbabilityMeasure

/-- The embedded point masses of two points are at ambient transport distance equal to the
ambient distance of the embedded points. -/
theorem wassersteinOnePrimal_map_dirac_dirac {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {i : X → Z}
    {j : Y → Z} (hi : Measurable i) (hj : Measurable j) (x : X) (y : Y) :
    wassersteinOnePrimal ((Measure.dirac x).toProbabilityMeasure.map i)
      ((Measure.dirac y).toProbabilityMeasure.map j) = edist (i x) (j y) := by
  have hx : (Measure.dirac x).toProbabilityMeasure.map i =
      (Measure.dirac (i x)).toProbabilityMeasure :=
    Subtype.ext (Measure.map_dirac' hi x)
  have hy : (Measure.dirac y).toProbabilityMeasure.map j =
      (Measure.dirac (j y)).toProbabilityMeasure :=
    Subtype.ext (Measure.map_dirac' hj y)
  rw [hx, hy, wassersteinOnePrimal_dirac_dirac_of_borel]

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure

/-- A four-step ambient transport chain: a probability `a` and a point mass `f` on one complete
separable space, compared through two probabilities `b`, `c` of a second space and a probability
`e` of the first, all embedded isometrically into one ambient. -/
theorem wassersteinOnePrimal_le_chain {X Y Z : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [CompleteSpace Y]
    [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (a e f : ProbabilityMeasure X) (b c : ProbabilityMeasure Y) {i : X → Z}
    {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    wassersteinOnePrimal a f ≤
      wassersteinOnePrimal (b.map j) (a.map i) + wassersteinOnePrimal b c +
        wassersteinOnePrimal (c.map j) (e.map i) + wassersteinOnePrimal e f := by
  rw [← wassersteinOnePrimal_map_eq_of_complete_source a f hi]
  calc wassersteinOnePrimal (a.map i) (f.map i)
      ≤ wassersteinOnePrimal (a.map i) (b.map j) + (wassersteinOnePrimal (b.map j) (c.map j) +
          (wassersteinOnePrimal (c.map j) (e.map i) +
            wassersteinOnePrimal (e.map i) (f.map i))) :=
        (wassersteinOnePrimal_map_triangle a b f hi hj hi).trans (add_le_add le_rfl
          ((wassersteinOnePrimal_map_triangle b c f hj hj hi).trans (add_le_add le_rfl
            (wassersteinOnePrimal_map_triangle c e f hj hi hi))))
    _ = _ := by
        rw [wassersteinOnePrimal_map_comm a b hi hj,
          wassersteinOnePrimal_map_eq_of_complete_source b c hj,
          wassersteinOnePrimal_map_eq_of_complete_source e f hi]
        ring

end MeasureTheory.ProbabilityMeasure

namespace Bamler.MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
  (C : Correspondence.{u, v} F A)

/-- **Ball mass from strict convergence and full support.** If probabilities at a time embedded
for every flow converge strictly within the correspondence, the limit probability has full
support, and points `x (some n)` converge strictly to `x none`, then points `y n` eventually
within distance `D` of `x (some n)` eventually carry a uniformly positive mass in the balls of
radius `D + 2`. -/
theorem eventually_le_measure_ball_of_dist_le {T : ℝ} (hT : ∀ o, T ∈ C.times o)
    (μ : ∀ o, ProbabilityMeasure ((F o).Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    (hfull : (μ none : Measure ((F none).Slice ⟨T, C.subset_domain none (hT none)⟩)).support =
      univ)
    (x : ∀ o, (F o).Slice ⟨T, C.subset_domain o (hT o)⟩)
    (hx : Tendsto (fun n => C.embedding (some n) ⟨T, hT (some n)⟩ (x (some n))) atTop
      (𝓝 (C.embedding none ⟨T, hT none⟩ (x none))))
    (y : ∀ n, (F (some n)).Slice ⟨T, C.subset_domain (some n) (hT (some n))⟩) {D : ℝ}
    (hy : ∀ᶠ n in atTop, dist (y n) (x (some n)) ≤ D) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (μ (some n) : Measure ((F (some n)).Slice
      ⟨T, C.subset_domain (some n) (hT (some n))⟩)) (Metric.ball (y n) (D + 2)) := by
  have hpos : (0 : ℝ≥0∞) < (μ none : Measure _) (Metric.ball (x none) 1) :=
    (Measure.mem_support_iff_forall (x none)).mp (hfull ▸ mem_univ _) _
      (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨c, hc0, hc⟩ := exists_between hpos
  refine ⟨c, hc0, ?_⟩
  filter_upwards [C.eventually_lt_measure_ball_of_strictlyConvergesWithin hT μ hμ x hx
    one_lt_two hc, hy] with n hn hyn
  refine hn.le.trans (measure_mono (Metric.ball_subset_ball' ?_))
  rw [dist_comm]
  linarith

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair

open MetricFlow MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- **The limit step of the proof of journal Theorem 8.3**, without a moment hypothesis. Let
metric flow pairs over an interval limit domain converge within a correspondence on compact
time-intervals, uniformly over `J`, all flows (the limit included) being `H`-concentrated. Let
`t < t'` be retained times, `t` a time of the limit pair and `t'` embedded for every pair, with
the distinguished probabilities at `t'` converging strictly. If every source slice at `t'` is a
length space and points `x₁, x₂` at `t'` converge strictly, then for every `ρ > 0` some point `z`
of the limit slice at `t` satisfies `d_{W₁}(ν_{xⱼ;t}, δ_z) ≤ d(x₁, x₂)/2 + √(H (t' - t)) + ρ`: it is
a point of small variance of the limit, given by journal Theorem 6.20 in its ball-mass form, of
the backward kernels of midpoints of the source points. -/
theorem ConvergesWithinOnCompacts.exists_wassersteinOnePrimal_kernel_le
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t t' : ℝ} (htt' : t < t') (htJ : t ∈ J)
    (ht'J : t' ∈ J) (ht : t ∈ (P none).times) (hT : ∀ o, t' ∈ C.times o)
    (hμ : C.StrictlyConvergesWithin hT
      fun o => (P o).conjugate.probability ⟨t', C.subset_domain o (hT o)⟩)
    (hlen : ∀ n, IsLengthSpace
      ((P (some n)).flow.Slice ⟨t', C.subset_domain (some n) (hT (some n))⟩))
    (x₁ x₂ : ∀ o, (P o).flow.Slice ⟨t', C.subset_domain o (hT o)⟩)
    (hx₁ : Tendsto (fun n => C.embedding (some n) ⟨t', hT (some n)⟩ (x₁ (some n))) atTop
      (𝓝 (C.embedding none ⟨t', hT none⟩ (x₁ none))))
    (hx₂ : Tendsto (fun n => C.embedding (some n) ⟨t', hT (some n)⟩ (x₂ (some n))) atTop
      (𝓝 (C.embedding none ⟨t', hT none⟩ (x₂ none))))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z : (P none).flow.Slice ⟨t, ht⟩,
      wassersteinOnePrimal ((P none).flow.kernelProbability ⟨t, ht⟩
          ⟨t', C.subset_domain none (hT none)⟩ (Subtype.mk_le_mk.2 htt'.le) (x₁ none))
          (Measure.dirac z).toProbabilityMeasure ≤
        ENNReal.ofReal (dist (x₁ none) (x₂ none) / 2 + Real.sqrt (H * (t' - t)) + ρ) ∧
      wassersteinOnePrimal ((P none).flow.kernelProbability ⟨t, ht⟩
          ⟨t', C.subset_domain none (hT none)⟩ (Subtype.mk_le_mk.2 htt'.le) (x₂ none))
          (Measure.dirac z).toProbabilityMeasure ≤
        ENNReal.ofReal (dist (x₁ none) (x₂ none) / 2 + Real.sqrt (H * (t' - t)) + ρ) := by
  classical
  set T' : ∀ o, (P o).times := fun o => ⟨t', C.subset_domain o (hT o)⟩ with hT'
  set d := dist (x₁ none) (x₂ none) with hd
  set σ := Real.sqrt (H * (t' - t)) with hσ
  have hρ8 : (0 : ℝ) < ρ / 8 := by positivity
  -- midpoints of the source points at the intrinsic time `t'`
  choose y hy using fun n => (hlen n).exists_max_dist_le (x₁ (some n)) (x₂ (some n)) hρ8
  -- strict convergence of the points gives convergence of their distances
  have hdist : Tendsto (fun n => dist (x₁ (some n)) (x₂ (some n))) atTop (𝓝 d) := by
    have h' := hx₁.dist hx₂
    rw [(C.isometry_embedding none _).dist_eq] at h'
    exact h'.congr fun n => (C.isometry_embedding (some n) _).dist_eq _ _
  -- the midpoints stay within bounded distance of the strictly converging points `x₁`
  have hyx : ∀ᶠ n in atTop, dist (y n) (x₁ (some n)) ≤ (d + 1) / 2 + ρ / 8 := by
    filter_upwards [hdist.eventually_lt_const (lt_add_one d)] with n hn
    rw [dist_comm]
    have := (le_max_left _ _).trans (hy n)
    linarith
  -- the uniform ball-mass bound of the midpoints (strict convergence and full support at `t'`)
  obtain ⟨c, hc, hball⟩ := C.eventually_le_measure_ball_of_dist_le hT
    (fun o => (P o).conjugate.probability ⟨t', C.subset_domain o (hT o)⟩) hμ
    ((P none).fullSupport (T' none)) x₁ hx₁ y hyx
  -- journal Theorem 6.20 in its ball-mass form
  obtain ⟨κ, hκ, ν, hvar, hconv⟩ := h.exists_kernelFlowFrom_limit_of_mem_times_of_ballMass hI hH
    T' tendsto_const_nhds ⟨t, (P none).subset ht, htt'⟩ y hc hball
  -- a point of small variance of the limit conjugate heat flow at time `t`
  have ht₀ : t ∈ (P none).times ∩ Iio t' := ⟨ht, htt'⟩
  set ν₀ := ν.probability ⟨t, ht₀⟩ with hν₀
  obtain ⟨z, hz⟩ := exists_metricVariance_dirac_le ν₀.toMeasure
  have hσ0 : (0 : ℝ) ≤ σ := Real.sqrt_nonneg _
  have hzW : wassersteinOnePrimal ν₀ (Measure.dirac z).toProbabilityMeasure ≤
      ENNReal.ofReal σ := by
    have hc' : 0 ≤ (H : ℝ) * (t' - t) := mul_nonneg H.2 (sub_nonneg.2 htt'.le)
    have hvt : metricVariance ν₀.toMeasure ν₀.toMeasure ≤ ENNReal.ofReal (H * (t' - t)) :=
      hvar ⟨t, ht₀⟩
    rw [wassersteinOnePrimal_comm]
    have h' := (wassersteinOnePrimal_le_metricVariance_rpow_half
      (Measure.dirac z).toProbabilityMeasure ν₀).trans
        (ENNReal.rpow_le_rpow (hz.trans hvt) (by norm_num : 0 ≤ 1 / (2 : ℝ)))
    simpa only [ENNReal.ofReal_rpow_of_nonneg hc' (by norm_num : 0 ≤ 1 / (2 : ℝ)),
      ← Real.sqrt_eq_rpow] using h'
  -- convergence at time `t` of the kernels of the midpoints to the limit flow (Theorem 6.20)
  obtain ⟨hC₀, hevE, hWE⟩ := hconv.exists_tendsto_at htJ ht₀
  -- convergence at time `t` of the kernels of the strictly converging points (Theorem 6.13)
  have htF : t ∈ J ∩ Iic t' := ⟨htJ, htt'.le⟩
  have htF₀ : t ∈ (P none).times ∩ Iic t' := ⟨ht, htt'.le⟩
  obtain ⟨hC₁, hevF₁, hWF₁⟩ :=
    (h.pointConvergesWithin hI hT ht'J x₁ hx₁).2.exists_tendsto_at htF htF₀
  obtain ⟨hC₂, hevF₂, hWF₂⟩ :=
    (h.pointConvergesWithin hI hT ht'J x₂ hx₂).2.exists_tendsto_at htF htF₀
  -- one index of the final subsequence at which every error is small
  have hm : Tendsto κ atTop atTop := hκ.tendsto_atTop
  have hρ8' : (0 : ℝ≥0∞) < ENNReal.ofReal (ρ / 8) := ENNReal.ofReal_pos.2 hρ8
  obtain ⟨k, hkE, hkWE, hkF₁, hkWF₁, hkF₂, hkWF₂, hkd⟩ := (hevE.and ((hWE _ hρ8').and
    ((hm.eventually hevF₁).and ((hm.eventually (hWF₁ _ hρ8')).and ((hm.eventually hevF₂).and
    ((hm.eventually (hWF₂ _ hρ8')).and (hm.eventually (hdist.eventually_lt_const
      (show d < d + ρ / 4 by linarith))))))))).exists
  set m := κ k with hmdef
  have hd0 : 0 ≤ d := dist_nonneg
  have hcm : t ∈ C.times (some m) := hkF₁.2
  have htm : t ∈ (P (some m)).times := C.subset_domain _ hcm
  have hle_m : (⟨t, htm⟩ : (P (some m)).times) ≤ T' (some m) := Subtype.mk_le_mk.2 htt'.le
  have hle₀ : (⟨t, ht⟩ : (P none).times) ≤ T' none := Subtype.mk_le_mk.2 htt'.le
  have hEm : wassersteinOnePrimal
      (((P (some m)).flow.kernelProbability ⟨t, htm⟩ (T' (some m)) hle_m (y m)).map
        (C.embedding (some m) ⟨t, hcm⟩)) (ν₀.map (C.embedding none ⟨t, hC₀⟩)) ≤
      ENNReal.ofReal (ρ / 8) := hkWE hkE.1 hkE.2
  have key (x : ∀ o, (P o).flow.Slice (T' o))
      (hxW : wassersteinOnePrimal
        (((P (some m)).flow.kernelProbability ⟨t, htm⟩ (T' (some m)) hle_m (x (some m))).map
          (C.embedding (some m) ⟨t, hcm⟩))
        (((P none).flow.kernelProbability ⟨t, ht⟩ (T' none) hle₀ (x none)).map
          (C.embedding none ⟨t, hC₀⟩)) ≤ ENNReal.ofReal (ρ / 8))
      (hxy : dist (x (some m)) (y m) ≤ (d + ρ / 4) / 2 + ρ / 8) :
      wassersteinOnePrimal ((P none).flow.kernelProbability ⟨t, ht⟩ (T' none) hle₀ (x none))
          (Measure.dirac z).toProbabilityMeasure ≤ ENNReal.ofReal (d / 2 + σ + ρ) := by
    have hb : wassersteinOnePrimal
        ((P (some m)).flow.kernelProbability ⟨t, htm⟩ (T' (some m)) hle_m (x (some m)))
        ((P (some m)).flow.kernelProbability ⟨t, htm⟩ (T' (some m)) hle_m (y m)) ≤
        ENNReal.ofReal ((d + ρ / 4) / 2 + ρ / 8) :=
      ((P (some m)).flow.wassersteinOnePrimal_kernel_le_edist _ _ hle_m _ _).trans
        (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy)
    calc _ ≤ _ := wassersteinOnePrimal_le_chain _ ν₀ _ _ _ (C.isometry_embedding none ⟨t, hC₀⟩)
          (C.isometry_embedding (some m) ⟨t, hcm⟩)
      _ ≤ ENNReal.ofReal (ρ / 8) + ENNReal.ofReal ((d + ρ / 4) / 2 + ρ / 8) +
          ENNReal.ofReal (ρ / 8) + ENNReal.ofReal σ :=
        add_le_add (add_le_add (add_le_add hxW hb) hEm) hzW
      _ = ENNReal.ofReal (ρ / 8 + ((d + ρ / 4) / 2 + ρ / 8) + ρ / 8 + σ) := by
        rw [ENNReal.ofReal_add (by linarith : 0 ≤ ρ / 8 + ((d + ρ / 4) / 2 + ρ / 8) + ρ / 8) hσ0,
          ENNReal.ofReal_add (by linarith : 0 ≤ ρ / 8 + ((d + ρ / 4) / 2 + ρ / 8)) hρ8.le,
          ENNReal.ofReal_add hρ8.le (by linarith : 0 ≤ (d + ρ / 4) / 2 + ρ / 8)]
      _ ≤ ENNReal.ofReal (d / 2 + σ + ρ) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨z, key x₁ (hkWF₁ hkF₁.1 hcm) ?_, key x₂ (hkWF₂ hkF₂.1 hcm) ?_⟩
  · have := (le_max_left _ _).trans (hy m)
    linarith
  · have := (le_max_right _ _).trans (hy m)
    rw [dist_comm]
    linarith

/-- **The limit step of the proof of journal Theorem 8.3 with an added moment hypothesis**
(deprecated): the first form, formerly
`ConvergesWithinOnCompacts.exists_wassersteinOnePrimal_kernel_le`. Let metric flow pairs over an
interval limit domain converge within a correspondence on compact time-intervals, uniformly
over `J`, all flows (the limit included) being `H`-concentrated. Let `t < t'` be retained times,
`t` a time of the limit pair and `t'` embedded for every pair, with the distinguished
probabilities at `t'` converging strictly and the limit one of finite first moment. If every
source slice at `t'` is a length space and points `x₁, x₂` at `t'` converge strictly, then for
every `ρ > 0` some point `z` of the limit slice at `t` satisfies
`d_{W₁}(ν_{xⱼ;t}, δ_z) ≤ d(x₁, x₂)/2 + √(H (t' - t)) + ρ`: it is a point of small variance of
the limit, given by journal Theorem 6.20, of the backward kernels of midpoints of the source
points. This is `ConvergesWithinOnCompacts.exists_wassersteinOnePrimal_kernel_le`: the moment
hypothesis `hmom` is not needed, and is kept only so that the statement is unchanged. -/
@[deprecated ConvergesWithinOnCompacts.exists_wassersteinOnePrimal_kernel_le +typeChanged
  (since := "2026-10-31")]
theorem ConvergesWithinOnCompacts.exists_wassersteinOnePrimal_kernel_le_of_hmom
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t t' : ℝ} (htt' : t < t') (htJ : t ∈ J)
    (ht'J : t' ∈ J) (ht : t ∈ (P none).times) (hT : ∀ o, t' ∈ C.times o)
    (hμ : C.StrictlyConvergesWithin hT
      fun o => (P o).conjugate.probability ⟨t', C.subset_domain o (hT o)⟩)
    (hmom : ∃ x₀ : (P none).flow.Slice ⟨t', C.subset_domain none (hT none)⟩,
      wassersteinOnePrimal ((P none).conjugate.probability ⟨t', C.subset_domain none (hT none)⟩)
        (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    (hlen : ∀ n, IsLengthSpace
      ((P (some n)).flow.Slice ⟨t', C.subset_domain (some n) (hT (some n))⟩))
    (x₁ x₂ : ∀ o, (P o).flow.Slice ⟨t', C.subset_domain o (hT o)⟩)
    (hx₁ : Tendsto (fun n => C.embedding (some n) ⟨t', hT (some n)⟩ (x₁ (some n))) atTop
      (𝓝 (C.embedding none ⟨t', hT none⟩ (x₁ none))))
    (hx₂ : Tendsto (fun n => C.embedding (some n) ⟨t', hT (some n)⟩ (x₂ (some n))) atTop
      (𝓝 (C.embedding none ⟨t', hT none⟩ (x₂ none))))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z : (P none).flow.Slice ⟨t, ht⟩,
      wassersteinOnePrimal ((P none).flow.kernelProbability ⟨t, ht⟩
          ⟨t', C.subset_domain none (hT none)⟩ (Subtype.mk_le_mk.2 htt'.le) (x₁ none))
          (Measure.dirac z).toProbabilityMeasure ≤
        ENNReal.ofReal (dist (x₁ none) (x₂ none) / 2 + Real.sqrt (H * (t' - t)) + ρ) ∧
      wassersteinOnePrimal ((P none).flow.kernelProbability ⟨t, ht⟩
          ⟨t', C.subset_domain none (hT none)⟩ (Subtype.mk_le_mk.2 htt'.le) (x₂ none))
          (Measure.dirac z).toProbabilityMeasure ≤
        ENNReal.ofReal (dist (x₁ none) (x₂ none) / 2 + Real.sqrt (H * (t' - t)) + ρ) :=
  have _ := hmom
  h.exists_wassersteinOnePrimal_kernel_le hI hH htt' htJ ht'J ht hT hμ hlen x₁ x₂ hx₁ hx₂ hρ

/-- **The limit step of the proof of journal Theorem 8.3**, without a moment hypothesis: the
former name of `ConvergesWithinOnCompacts.exists_wassersteinOnePrimal_kernel_le`. -/
@[deprecated (since := "2026-10-31")]
alias ConvergesWithinOnCompacts.exists_wassersteinOnePrimal_kernel_le' :=
  ConvergesWithinOnCompacts.exists_wassersteinOnePrimal_kernel_le

/-- A Lebesgue-null set of reals misses some point of every nonempty open interval. -/
theorem _root_.exists_mem_Ioo_notMem_of_volume_eq_zero {B : Set ℝ} (hB : volume B = 0) {a b : ℝ}
    (hab : a < b) : ∃ τ ∈ Ioo a b, τ ∉ B := by
  by_contra hcon
  push Not at hcon
  have hle : volume (Ioo a b) ≤ volume B := measure_mono hcon
  rw [Real.volume_Ioo, hB, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  linarith

/-- **Journal Theorem 8.3**, the pointwise core, without a moment hypothesis. After the
time-wise subsequence of journal Lemma 6.3 indexed by `κ` with exceptional sets `E N`, the limit
flow is intrinsic at every time `t` of the limit pair outside `⋂ N, E N` at which it is future
continuous and which precedes some time of the limit interval, provided the later times outside
a null set `B` are good: there the sources are intrinsic, the convergence is time-wise, and the
limit pair is defined. -/
theorem ConvergesWithinOnCompacts.isIntrinsicAt_of_good {κ : ℕ → ℕ} {E : ℕ → Set ℝ}
    (hI : (I none).OrdConnected) (hanti : Antitone E)
    (hconvN : ∀ N, ConvergesWithinOnCompacts (fun o => P (o.map κ)) (C.reindex (Option.map κ))
      (I none \ E N))
    {H : ℝ≥0} (hH : ∀ o, (P o).flow.IsHConcentrated H) {B : Set ℝ} (hB : volume B = 0)
    (hgood : ∀ τ ∈ I none, τ ∉ B → ∃ _ : τ ∈ (P none).times, τ ∉ ⋂ N, E N ∧
      ∀ n (hn : τ ∈ (P (some (κ n))).times), (P (some (κ n))).flow.IsIntrinsicAt ⟨τ, hn⟩)
    (t : (P none).times) (htE : (t : ℝ) ∉ ⋂ N, E N) (hc : (P none).flow.IsFutureContinuousAt t)
    (hlater : ∃ s ∈ I none, (t : ℝ) < s) : (P none).flow.IsIntrinsicAt t := by
  classical
  obtain ⟨s, hs, hts⟩ := hlater
  -- good times in every interval `(a, b)` with `t ≤ a < b ≤ s`
  have hgoodIn : ∀ a b : ℝ, (t : ℝ) ≤ a → a < b → b ≤ s → ∃ τ : (P none).times,
      (τ : ℝ) ∈ Ioo a b ∧ (τ : ℝ) ∉ B := by
    intro a b hta hab hbs
    obtain ⟨τ, hτab, hτB⟩ := exists_mem_Ioo_notMem_of_volume_eq_zero hB hab
    have hτI : τ ∈ I none :=
      hI.out ((P none).subset t.2) hs ⟨hta.trans hτab.1.le, hτab.2.le.trans hbs⟩
    exact ⟨⟨τ, (hgood τ hτI hτB).1⟩, hτab, hτB⟩
  refine isLengthSpace_of_forall_exists_max_dist_le fun x₁ x₂ ε hε => ?_
  -- a terminal good time, and good times decreasing to `t` below it
  obtain ⟨T₀, hT₀, -⟩ := hgoodIn t s le_rfl hts le_rfl
  have hτ (k : ℕ) := hgoodIn t (min (T₀ : ℝ) (t + 1 / ((k : ℝ) + 1))) le_rfl
    (lt_min hT₀.1 (lt_add_of_pos_right _ Nat.one_div_pos_of_nat))
    ((min_le_left _ _).trans hT₀.2.le)
  choose τ hτI hτB using hτ
  have hτT₀ (k : ℕ) : τ k ≤ T₀ := Subtype.coe_le_coe.1 ((hτI k).2.le.trans (min_le_left _ _))
  have hτlim : Tendsto (fun k => (τ k : ℝ)) atTop (𝓝 (t : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k => (hτI k).1.le) fun k => (hτI k).2.le.trans (min_le_right _ _)
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htT₀ : t < T₀ := Subtype.coe_lt_coe.1 hT₀.1
  -- journal Proposition 4.14 in the limit flow
  obtain ⟨y₁, y₂, hw₁, hw₂, hd⟩ :=
    (P none).flow.exists_two_point_approximations_of_futureContinuous_of_terminal (hH none) t T₀
      htT₀ hc τ (fun k => Subtype.coe_le_coe.1 (hτI k).1.le) hτT₀ hτlim
      (Classical.choice ((P none).nonempty_slice T₀)) x₁ x₂
      ((P none).sliceSupport_eq_univ t ▸ mem_univ x₁)
      ((P none).sliceSupport_eq_univ t ▸ mem_univ x₂)
  have hε8 : (0 : ℝ) < ε / 8 := by positivity
  have hsq : Tendsto (fun k => Real.sqrt ((H : ℝ) * ((τ k : ℝ) - (t : ℝ)))) atTop (𝓝 0) := by
    have h' := ((tendsto_const_nhds (x := (H : ℝ))).mul
      (hτlim.sub (tendsto_const_nhds (x := (t : ℝ))))).sqrt
    simpa only [sub_self, mul_zero, Real.sqrt_zero] using h'
  obtain ⟨k, hk₁, hk₂, hkd, hksq⟩ := ((hw₁.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε8))).and ((hw₂.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε8))).and ((hd.eventually
    (gt_mem_nhds (lt_add_of_pos_right (dist x₁ x₂) hε8))).and
    (hsq.eventually (gt_mem_nhds hε8))))).exists
  -- the good later time `t'`
  set t' : ℝ := (τ k : ℝ) with ht'
  have htt' : (t : ℝ) < t' := (hτI k).1
  have ht'I : t' ∈ I none := (P none).subset (τ k).2
  obtain ⟨_ht'τ, ht'E, hint'⟩ := hgood t' ht'I (hτB k)
  obtain ⟨M₁, hM₁⟩ : ∃ M, (t : ℝ) ∉ E M := by simpa only [mem_iInter, not_forall] using htE
  obtain ⟨M₂, hM₂⟩ : ∃ M, t' ∉ E M := by simpa only [mem_iInter, not_forall] using ht'E
  set M := max M₁ M₂
  have htJ : (t : ℝ) ∈ I none \ E M :=
    ⟨(P none).subset t.2, fun hb => hM₁ (hanti (le_max_left M₁ M₂) hb)⟩
  have ht'J : t' ∈ I none \ E M := ⟨ht'I, fun hb => hM₂ (hanti (le_max_right M₁ M₂) hb)⟩
  have hconv := hconvN M
  -- eventual embedding at `t'` and strict convergence of the distinguished probabilities there
  obtain ⟨hC', hev', hW'⟩ :=
    hconv.conjugateFlowConvergesWithinOnCompacts.exists_tendsto_at ht'J (τ k).2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev'
  have hg : StrictMono fun n : ℕ => n + N₀ := fun a b hab => Nat.add_lt_add_right hab N₀
  have h'' : ConvergesWithinOnCompacts (fun o => P ((o.map fun n => n + N₀).map κ))
      ((C.reindex (Option.map κ)).reindex (Option.map fun n => n + N₀)) (I none \ E M) :=
    hconv.comp_strictMono hg
  have hT : ∀ o,
      t' ∈ ((C.reindex (Option.map κ)).reindex (Option.map fun n => n + N₀)).times o := by
    intro o
    cases o with
    | none => exact hC'
    | some n => exact (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2
  have hμ'' :
      ((C.reindex (Option.map κ)).reindex (Option.map fun n => n + N₀)).StrictlyConvergesWithin
      hT fun o => (P ((o.map fun n => n + N₀).map κ)).conjugate.probability
        ⟨t', ((C.reindex (Option.map κ)).reindex (Option.map fun n => n + N₀)).subset_domain o
          (hT o)⟩ := by
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    filter_upwards [(tendsto_add_atTop_nat N₀).eventually (hW' δ hδ)] with n hn
    exact hn (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1 (hT (some n))
  -- strictly converging source points
  have hfull := (P none).fullSupport (τ k)
  obtain ⟨s₁, hs₁⟩ := Correspondence.exists_tendsto_embedding_of_strictlyConvergesWithin _ hT _
    hμ'' hfull (y₁ k)
  obtain ⟨s₂, hs₂⟩ := Correspondence.exists_tendsto_embedding_of_strictlyConvergesWithin _ hT _
    hμ'' hfull (y₂ k)
  let xs₁ : ∀ o, (P ((o.map fun n => n + N₀).map κ)).flow.Slice
      ⟨t', ((C.reindex (Option.map κ)).reindex (Option.map fun n => n + N₀)).subset_domain o
        (hT o)⟩ := fun o =>
    match o with
    | none => y₁ k
    | some n => s₁ n
  let xs₂ : ∀ o, (P ((o.map fun n => n + N₀).map κ)).flow.Slice
      ⟨t', ((C.reindex (Option.map κ)).reindex (Option.map fun n => n + N₀)).subset_domain o
        (hT o)⟩ := fun o =>
    match o with
    | none => y₂ k
    | some n => s₂ n
  -- the limit step
  have hlen : ∀ n, IsLengthSpace ((P (some (κ (n + N₀)))).flow.Slice
      ⟨t', ((C.reindex (Option.map κ)).reindex (Option.map fun n => n + N₀)).subset_domain
        (some n) (hT (some n))⟩) :=
    fun n => hint' (n + N₀) _
  obtain ⟨z, hz₁, hz₂⟩ := h''.exists_wassersteinOnePrimal_kernel_le hI (fun o => hH _) htt' htJ
    ht'J t.2 hT hμ'' hlen xs₁ xs₂ hs₁ hs₂ hε8
  refine ⟨z, max_le ?_ ?_⟩
  · have h1 := wassersteinOnePrimal_triangle (Measure.dirac x₁).toProbabilityMeasure
      ((P none).flow.kernelProbability t (τ k) (Subtype.coe_le_coe.1 (hτI k).1.le) (y₁ k))
      (Measure.dirac z).toProbabilityMeasure
    rw [wassersteinOnePrimal_dirac_dirac_of_borel, wassersteinOnePrimal_comm
      (Measure.dirac x₁).toProbabilityMeasure] at h1
    have h2 := h1.trans (add_le_add hk₁.le hz₁)
    rw [← ENNReal.ofReal_add hε8.le (by positivity), edist_dist,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have : dist (y₁ k) (y₂ k) < dist x₁ x₂ + ε / 8 := hkd
    linarith
  · have h1 := wassersteinOnePrimal_triangle (Measure.dirac x₂).toProbabilityMeasure
      ((P none).flow.kernelProbability t (τ k) (Subtype.coe_le_coe.1 (hτI k).1.le) (y₂ k))
      (Measure.dirac z).toProbabilityMeasure
    rw [wassersteinOnePrimal_dirac_dirac_of_borel, wassersteinOnePrimal_comm
      (Measure.dirac x₂).toProbabilityMeasure] at h1
    have h2 := h1.trans (add_le_add hk₂.le hz₂)
    rw [← ENNReal.ofReal_add hε8.le (by positivity), edist_dist,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have : dist (y₁ k) (y₂ k) < dist x₁ x₂ + ε / 8 := hkd
    rw [dist_comm]
    linarith

/-- **Journal Theorem 8.3**, the pointwise core, with the good later times also required to have
limit probabilities of finite first moment (deprecated; the first form, formerly
`ConvergesWithinOnCompacts.isIntrinsicAt_of_good`): the special case of the present
`ConvergesWithinOnCompacts.isIntrinsicAt_of_good`, whose good times need not satisfy the moment
condition. After the time-wise subsequence of journal Lemma 6.3 indexed by `κ` with exceptional
sets `E N`, the limit flow is intrinsic at every time `t` of the limit pair outside `⋂ N, E N` at
which it is future continuous and which precedes some time of the limit interval, provided the
later times outside a null set `B` are good: there the sources are intrinsic, the convergence is
time-wise, the limit pair is defined, and its distinguished probability has finite first
moment. -/
@[deprecated ConvergesWithinOnCompacts.isIntrinsicAt_of_good +typeChanged (since := "2026-10-31")]
theorem ConvergesWithinOnCompacts.isIntrinsicAt_of_good_of_hmom {κ : ℕ → ℕ} {E : ℕ → Set ℝ}
    (hI : (I none).OrdConnected) (hanti : Antitone E)
    (hconvN : ∀ N, ConvergesWithinOnCompacts (fun o => P (o.map κ)) (C.reindex (Option.map κ))
      (I none \ E N))
    {H : ℝ≥0} (hH : ∀ o, (P o).flow.IsHConcentrated H) {B : Set ℝ} (hB : volume B = 0)
    (hgood : ∀ τ ∈ I none, τ ∉ B → ∃ hτ : τ ∈ (P none).times, τ ∉ ⋂ N, E N ∧
      (∀ n (hn : τ ∈ (P (some (κ n))).times), (P (some (κ n))).flow.IsIntrinsicAt ⟨τ, hn⟩) ∧
      ∃ x₀ : (P none).flow.Slice ⟨τ, hτ⟩, wassersteinOnePrimal
        ((P none).conjugate.probability ⟨τ, hτ⟩) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    (t : (P none).times) (htE : (t : ℝ) ∉ ⋂ N, E N) (hc : (P none).flow.IsFutureContinuousAt t)
    (hlater : ∃ s ∈ I none, (t : ℝ) < s) : (P none).flow.IsIntrinsicAt t :=
  ConvergesWithinOnCompacts.isIntrinsicAt_of_good hI hanti hconvN hH hB
    (fun τ hτI hτB => (hgood τ hτI hτB).imp fun _ hτ => ⟨hτ.1, hτ.2.1⟩) t htE hc hlater

/-- **Journal Theorem 8.3**, the pointwise core, without a moment hypothesis: the former name of
`ConvergesWithinOnCompacts.isIntrinsicAt_of_good`. -/
@[deprecated (since := "2026-10-31")]
alias ConvergesWithinOnCompacts.isIntrinsicAt_of_good' :=
  ConvergesWithinOnCompacts.isIntrinsicAt_of_good

/-- **Journal Theorem 8.3** (`Thm_intrinsic_limit`), as printed. Let metric flow pairs over an
interval limit domain converge within a correspondence on compact time-intervals (uniformly over
any `J`), the flows `𝒳ⁱ`, `i ∈ ℕ ∪ {∞}`, being `H`-concentrated for one `H`. If every source flow
is almost always intrinsic, then so is the limit flow.

The concentration hypothesis is stated for every `i ∈ ℕ ∪ {∞}`, the limit included, which is the
natural reading of the printed sentence (it carries no index qualifier, unlike the intrinsic
hypothesis "for all `i ∈ ℕ`"). No moment hypothesis is assumed: journal Theorem 6.20 is applied in
its ball-mass form, whose hypothesis holds for the midpoints of the proof by strict convergence
and full support (`Correspondence.eventually_le_measure_ball_of_dist_le`).

This statement had the name `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic'` (now a deprecated
alias); the first form, with the moment hypothesis `hmom`, is
`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_hmom`. -/
theorem ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) {H : ℝ≥0} (hH : ∀ o, (P o).flow.IsHConcentrated H)
    (hint : ∀ n, (P (some n)).flow.IsAlmostAlwaysIntrinsic) :
    (P none).flow.IsAlmostAlwaysIntrinsic := by
  classical
  -- journal Lemma 6.3: one subsequence converging time-wise outside a null set
  obtain ⟨κ, -, E, hanti, -, -, hnull, -, hconvN, -⟩ := h.exists_subsequence_timewise hI
  -- the null set of bad later times
  set B₁ := ⋃ n, Subtype.val '' {t : (P (some n)).times | ¬ (P (some n)).flow.IsIntrinsicAt t}
    with hB₁
  have hB : volume (B₁ ∪ (⋂ N, E N) ∪ (I none \ (P none).times)) = 0 :=
    measure_union_null (measure_union_null (measure_iUnion_null hint) hnull) (P none).null_compl
  have hgood : ∀ τ ∈ I none, τ ∉ B₁ ∪ (⋂ N, E N) ∪ (I none \ (P none).times) →
      ∃ _ : τ ∈ (P none).times, τ ∉ ⋂ N, E N ∧
        ∀ n (hn : τ ∈ (P (some (κ n))).times), (P (some (κ n))).flow.IsIntrinsicAt ⟨τ, hn⟩ := by
    intro τ hτI hτB
    have hτt : τ ∈ (P none).times := by
      by_contra h'
      exact hτB (Or.inr ⟨hτI, h'⟩)
    refine ⟨hτt, fun h' => hτB (Or.inl (Or.inr h')), fun n hn => ?_⟩
    by_contra h'
    exact hτB (Or.inl (Or.inl (mem_iUnion.2 ⟨κ n, ⟨τ, hn⟩, h', rfl⟩)))
  -- the non-intrinsic times lie in a countable set and a null set
  have hsub : Subtype.val '' {t : (P none).times | ¬ (P none).flow.IsIntrinsicAt t} ⊆
      Subtype.val '' {t : (P none).times | ¬ (P none).flow.IsTimeContinuousAt t} ∪
        {s | s ∈ I none ∧ ∀ r ∈ I none, r ≤ s} ∪ ⋂ N, E N := by
    rintro _ ⟨t, ht, rfl⟩
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨hc, hlast⟩, hE⟩ := hcon
    have hc' : (P none).flow.IsTimeContinuousAt t := by
      by_contra h'
      exact hc ⟨t, h', rfl⟩
    have hlater : ∃ s ∈ I none, (t : ℝ) < s := by
      by_contra h'
      push Not at h'
      exact hlast ⟨(P none).subset t.2, h'⟩
    exact ht (ConvergesWithinOnCompacts.isIntrinsicAt_of_good hI hanti hconvN hH hB hgood t hE
      (hc'.future _ t) hlater)
  have hlast : {s | s ∈ I none ∧ ∀ r ∈ I none, r ≤ s}.Subsingleton :=
    fun a ha b hb => le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)
  exact measure_mono_null hsub (measure_union_null (measure_union_null
    ((((P none).countable_not_isTimeContinuousAt (hH none)).image _).measure_zero _)
    (hlast.countable.measure_zero _)) hnull)

/-- **Journal Theorem 8.3 with an added moment hypothesis** (deprecated): the first form of the
theorem, formerly `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic`, which assumes that the
distinguished probability of the limit pair has finite first moment at almost every time. It is
the printed theorem `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic`: the moment hypothesis
`hmom` is not needed, and is kept only so that the statement is unchanged. -/
@[deprecated ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic +typeChanged
  (since := "2026-10-31")]
theorem ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_hmom
    (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) {H : ℝ≥0} (hH : ∀ o, (P o).flow.IsHConcentrated H)
    (hint : ∀ n, (P (some n)).flow.IsAlmostAlwaysIntrinsic)
    (hmom : volume (Subtype.val '' {t : (P none).times | ∀ x₀ : (P none).flow.Slice t,
      wassersteinOnePrimal ((P none).conjugate.probability t)
        (Measure.dirac x₀).toProbabilityMeasure = ∞}) = 0) :
    (P none).flow.IsAlmostAlwaysIntrinsic :=
  have _ := hmom
  h.isAlmostAlwaysIntrinsic hI hH hint

end Bamler.MetricFlowPair
