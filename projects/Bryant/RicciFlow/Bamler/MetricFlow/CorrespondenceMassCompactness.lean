/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.AmbientPortmanteau
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric
import RicciFlow.Bamler.MetricFlow.Correspondence
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.UniformSpace.CompleteSeparated
/-! # Points carrying mass subconverge in the completion

The first step of journal Claim 9.23.3 (Bamler, *Compactness theory of the space of super Ricci
flows*, Lemma 9.23): if `(φ^i_t)_* μ^i_t → (φ^∞_t)_* μ^∞_t` in `W₁` in an ambient slice `Z_t` and
the balls `B(z_i, r')` around points `z_i ∈ Z_t` keep mass bounded below for every small `r'`, then
a subsequence of `z_i` converges in the completion of `Z_t`, to a point of the support of the limit
measure, hence of `φ^∞_t(X^∞_t)`.

The ambient slices of a correspondence are only metric spaces (`Correspondence.metric`), so the
statements make no completeness, separability or second-countability assumption on `Z`; the
measurable structure only has to contain the open sets.

- `wassersteinOnePrimal_comm_of_opensMeasurable`: deprecated; the symmetry of the primal
  distance without second countability is now `wassersteinOnePrimal_comm` itself.
- `measure_ball_le_measure_ball_add_wassersteinOnePrimal`: `μ(B(z, r)) ≤ ν(B(z, 2r)) + W₁(ν, μ)/r`.
- `exists_subseq_tendsto_completion_of_measure_ball`: the subsequence and its limit `w` in the
  completion, with `ν(B(w, r) ∩ Z) > 0` for every `r > 0`.
- `exists_subseq_tendsto_of_measure_ball_of_isComplete`: if `ν` is carried by a complete subset
  `K ⊆ Z`, the subsequence converges in `Z` to a point of `K`.
- `Bamler.MetricFlow.Correspondence.exists_subseq_tendsto_embedding_of_measure_ball`: the form of
  Claim 9.23.3: the limit measure is the image of a probability on a (complete) flow slice under
  its correspondence embedding, and the subsequence converges to the image of a slice point.
-/
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
universe u v
noncomputable section
namespace MeasureTheory.ProbabilityMeasure
variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

omit [OpensMeasurableSpace Z] in
/-- The primal transport distance is symmetric on any pseudometric space. Deprecated: this is now
`wassersteinOnePrimal_comm`, which needs neither `OpensMeasurableSpace` nor
`SecondCountableTopology` (review R-923m, advisory A7). -/
@[deprecated wassersteinOnePrimal_comm (since := "2026-11-01")]
theorem wassersteinOnePrimal_comm_of_opensMeasurable (μ ν : ProbabilityMeasure Z) :
    wassersteinOnePrimal μ ν = wassersteinOnePrimal ν μ :=
  wassersteinOnePrimal_comm μ ν

/-- **Mass near a point survives transport**: `μ(B(z, r)) ≤ ν(B(z, 2r)) + r⁻¹ W₁(ν, μ)`, in any
pseudometric space whose measurable structure contains the open sets. -/
theorem measure_ball_le_measure_ball_add_wassersteinOnePrimal (μ ν : ProbabilityMeasure Z) (z : Z)
    {r : ℝ} (hr : 0 < r) :
    (μ : Measure Z) (ball z r) ≤
      (ν : Measure Z) (ball z (2 * r)) + (ENNReal.ofReal r)⁻¹ * wassersteinOnePrimal ν μ := by
  set k : ℝ≥0 := (Real.toNNReal r)⁻¹ with hk
  have hk' : ((k : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal r)⁻¹ := by
    rw [hk, ENNReal.coe_inv (Real.toNNReal_pos.mpr hr).ne']
    rfl
  have hone : ∀ y ∈ ball z r, openCutoff (ball z (2 * r)) k y = 1 := by
    intro y hy
    unfold openCutoff
    apply min_eq_left
    have hinf : ENNReal.ofReal r ≤ infEDist y (ball z (2 * r))ᶜ := by
      refine le_infEDist.mpr fun w hw => ?_
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have hw' : 2 * r ≤ dist w z := not_lt.mp hw
      have hy' : dist y z < r := hy
      linarith [dist_triangle w y z, dist_comm y w]
    calc (1 : ℝ≥0∞) = (ENNReal.ofReal r)⁻¹ * ENNReal.ofReal r :=
          (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).symm
      _ ≤ k * infEDist y (ball z (2 * r))ᶜ := by
          rw [hk']
          gcongr
  calc (μ : Measure Z) (ball z r) = ∫⁻ y, (ball z r).indicator 1 y ∂(μ : Measure Z) :=
        (lintegral_indicator_one measurableSet_ball).symm
    _ ≤ ∫⁻ y, openCutoff (ball z (2 * r)) k y ∂(μ : Measure Z) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ ball z r
        · rw [indicator_of_mem hy, hone y hy]
          rfl
        · rw [indicator_of_notMem hy]
          exact bot_le
    _ ≤ ∫⁻ y, openCutoff (ball z (2 * r)) k y ∂(ν : Measure Z) +
          k * wassersteinOnePrimal ν μ :=
        lintegral_le_lintegral_add_mul_wassersteinOnePrimal ν μ (measurable_openCutoff _ k)
          (openCutoff_le_add _ k)
    _ ≤ (ν : Measure Z) (ball z (2 * r)) + (ENNReal.ofReal r)⁻¹ * wassersteinOnePrimal ν μ := by
        rw [hk']
        gcongr
        rw [← lintegral_indicator_one measurableSet_ball]
        exact lintegral_mono fun y => openCutoff_le_indicator _ k y

/-- Under `W₁` convergence `μ_n → ν`, a uniform lower bound for the `μ_n`-mass of the balls
`B(z_n, r)` gives, for large `n`, half that bound for the `ν`-mass of the balls `B(z_n, 2r)`. -/
theorem eventually_le_measure_ball_of_tendsto_wassersteinOnePrimal
    {μ : ℕ → ProbabilityMeasure Z} {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun n => wassersteinOnePrimal (μ n) ν) atTop (𝓝 0)) {z : ℕ → Z} {r : ℝ}
    (hr : 0 < r) {m : ℝ≥0∞} (hm : 0 < m)
    (hmass : ∀ᶠ n in atTop, m ≤ (μ n : Measure Z) (ball (z n) r)) :
    ∀ᶠ n in atTop, m / 2 ≤ (ν : Measure Z) (ball (z n) (2 * r)) := by
  have hW : Tendsto (fun n => (ENNReal.ofReal r)⁻¹ * wassersteinOnePrimal ν (μ n)) atTop
      (𝓝 0) := by
    have h' : Tendsto (fun n => wassersteinOnePrimal ν (μ n)) atTop (𝓝 0) :=
      hμ.congr fun n => wassersteinOnePrimal_comm _ _
    have := ENNReal.Tendsto.const_mul h'
      (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr).ne'))
    rwa [mul_zero] at this
  filter_upwards [hmass, hW.eventually_lt_const (ENNReal.half_pos hm.ne')] with n hn hWn
  by_contra hlt
  rw [not_le] at hlt
  have h₁ := hn.trans (measure_ball_le_measure_ball_add_wassersteinOnePrimal (μ n) ν (z n) hr)
  have h₂ : (ν : Measure Z) (ball (z n) (2 * r)) +
      (ENNReal.ofReal r)⁻¹ * wassersteinOnePrimal ν (μ n) < m / 2 + m / 2 :=
    ENNReal.add_lt_add hlt hWn
  rw [ENNReal.add_halves] at h₂
  exact lt_irrefl m (h₁.trans_lt h₂)

/-- **Points carrying mass subconverge in the completion** (journal Claim 9.23.3, first step):
let `μ_n → ν` in the primal `W₁` distance of a pseudometric space `Z`, and let points `z_n` be such
that, for every radius `r ∈ (0, r₀]`, the balls `B(z_n, r)` eventually have `μ_n`-mass at least
some `m(r) > 0`. Then a subsequence of `z_n` converges in the completion of `Z` to a point `w`
whose balls carry positive `ν`-mass: `ν{y | d(y, w) < r} > 0` for every `r > 0`. -/
theorem exists_subseq_tendsto_completion_of_measure_ball
    {μ : ℕ → ProbabilityMeasure Z} {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun n => wassersteinOnePrimal (μ n) ν) atTop (𝓝 0)) {z : ℕ → Z} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hmass : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ m : ℝ≥0∞, 0 < m ∧ ∀ᶠ n in atTop, m ≤ (μ n : Measure Z) (ball (z n) r)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : UniformSpace.Completion Z,
      Tendsto (fun k => (z (φ k) : UniformSpace.Completion Z)) atTop (𝓝 w) ∧
      ∀ r : ℝ, 0 < r → 0 < (ν : Measure Z) {y | dist (y : UniformSpace.Completion Z) w < r} := by
  classical
  have hkey (r : ℝ) (hr : 0 < r) (hrr : r ≤ r₀) :
      ∃ m : ℝ≥0∞, 0 < m ∧ ∀ᶠ n in atTop, m ≤ (ν : Measure Z) (ball (z n) (2 * r)) := by
    obtain ⟨m, hm, hev⟩ := hmass r hr hrr
    exact ⟨m / 2, ENNReal.half_pos hm.ne',
      eventually_le_measure_ball_of_tendsto_wassersteinOnePrimal hμ hr hm hev⟩
  -- the points form a totally bounded set: a separated sequence would give infinitely many
  -- disjoint balls of `ν`-mass bounded below
  have htb : TotallyBounded (range z) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    by_contra hne
    have hstep : ∀ s : Finset Z, (∀ x ∈ s, x ∈ range z) →
        ∃ y, y ∈ range z ∧ ∀ x ∈ s, ε ≤ dist x y := by
      intro s _
      have h : ¬ range z ⊆ ⋃ y ∈ (s : Set Z), ball y ε := fun hsub =>
        hne ⟨s, s.finite_toSet, hsub⟩
      obtain ⟨y, hy, hyn⟩ := not_subset.mp h
      refine ⟨y, hy, fun x hx => ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      exact hyn (mem_biUnion hx (mem_ball.mpr (by rwa [dist_comm])))
    obtain ⟨u, hu, hsep⟩ := exists_seq_of_forall_finset_exists (fun y => y ∈ range z)
      (fun x y => ε ≤ dist x y) hstep
    choose idx hidx using hu
    have hinj : Function.Injective idx := by
      intro a b hab
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with h | h
      · have h' := hsep a b h
        rw [← hidx a, ← hidx b, hab, dist_self] at h'
        linarith
      · have h' := hsep b a h
        rw [← hidx a, ← hidx b, hab, dist_self] at h'
        linarith
    set ρ := min (ε / 4) r₀ with hρ
    have hρ0 : 0 < ρ := lt_min (by positivity) hr₀
    have hρle : ρ ≤ ε / 4 := min_le_left _ _
    obtain ⟨m, hm, hev⟩ := hkey ρ hρ0 (min_le_right _ _)
    have hev' : ∀ᶠ j in atTop, m ≤ (ν : Measure Z) (ball (u j) (2 * ρ)) := by
      filter_upwards [hinj.nat_tendsto_atTop.eventually hev] with j hj
      rwa [← hidx j]
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hev'
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hm.ne' ENNReal.one_ne_top
    have hdisj : PairwiseDisjoint (↑(Finset.Ico J₀ (J₀ + N)) : Set ℕ)
        fun j => ball (u j) (2 * ρ) := by
      intro a _ b _ hab
      rcases lt_or_gt_of_ne hab with h | h
      · exact ball_disjoint_ball (by linarith [hsep a b h])
      · exact ball_disjoint_ball (by rw [dist_comm]; linarith [hsep b a h])
    have hsum : ∑ j ∈ Finset.Ico J₀ (J₀ + N), (ν : Measure Z) (ball (u j) (2 * ρ)) ≤ 1 := by
      rw [← measure_biUnion_finset hdisj fun j _ => measurableSet_ball]
      exact prob_le_one
    have hge : (N : ℝ≥0∞) * m ≤
        ∑ j ∈ Finset.Ico J₀ (J₀ + N), (ν : Measure Z) (ball (u j) (2 * ρ)) := by
      have := Finset.card_nsmul_le_sum (Finset.Ico J₀ (J₀ + N))
        (fun j => (ν : Measure Z) (ball (u j) (2 * ρ))) m
        fun j hj => hJ₀ j (Finset.mem_Ico.mp hj).1
      simpa [Nat.card_Ico, nsmul_eq_mul] using this
    exact lt_irrefl 1 (hN.trans_le (hge.trans hsum))
  -- compactness of the closure in the completion
  have hcpt : IsCompact (closure (((↑) : Z → UniformSpace.Completion Z) '' range z)) :=
    (htb.image (UniformSpace.Completion.uniformContinuous_coe Z)).closure.isCompact_of_isClosed
      isClosed_closure
  obtain ⟨w, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq
    (x := fun n => (z n : UniformSpace.Completion Z))
    fun n => subset_closure ⟨z n, mem_range_self n, rfl⟩
  refine ⟨φ, hφ, w, hlim, fun r hr => ?_⟩
  -- the limit point is in the support of the image of `ν`
  set ρ := min (r / 4) r₀ with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) hr₀
  have hρle : ρ ≤ r / 4 := min_le_left _ _
  obtain ⟨m, hm, hev⟩ := hkey ρ hρ0 (min_le_right _ _)
  obtain ⟨k, hk₁, hk₂⟩ := ((hφ.tendsto_atTop.eventually hev).and
    (hlim.eventually (ball_mem_nhds w (by positivity : (0 : ℝ) < r / 2)))).exists
  refine hm.trans_le (hk₁.trans (measure_mono fun y hy => ?_))
  have h₁ : dist (y : UniformSpace.Completion Z) (z (φ k)) < 2 * ρ := by
    rw [UniformSpace.Completion.dist_eq]
    exact hy
  have h₂ : dist ((z (φ k) : UniformSpace.Completion Z)) w < r / 2 := mem_ball.mp hk₂
  change dist (y : UniformSpace.Completion Z) w < r
  linarith [dist_triangle (y : UniformSpace.Completion Z) (z (φ k)) w]

/-- **Points carrying mass subconverge to a point of a complete carrier**: under the hypotheses of
`exists_subseq_tendsto_completion_of_measure_ball`, if `ν` is carried by a complete subset `K` of
`Z` (`ν(Kᶜ) = 0`), a subsequence of `z_n` converges in `Z` to a point of `K`. -/
theorem exists_subseq_tendsto_of_measure_ball_of_isComplete
    {μ : ℕ → ProbabilityMeasure Z} {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun n => wassersteinOnePrimal (μ n) ν) atTop (𝓝 0)) {z : ℕ → Z} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hmass : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ m : ℝ≥0∞, 0 < m ∧ ∀ᶠ n in atTop, m ≤ (μ n : Measure Z) (ball (z n) r))
    {K : Set Z} (hK : IsComplete K) (hνK : (ν : Measure Z) Kᶜ = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y ∈ K, Tendsto (fun k => z (φ k)) atTop (𝓝 y) := by
  obtain ⟨φ, hφ, w, hlim, hsupp⟩ := exists_subseq_tendsto_completion_of_measure_ball hμ hr₀ hmass
  have hind := UniformSpace.Completion.isUniformInducing_coe Z
  have hKc : IsComplete (((↑) : Z → UniformSpace.Completion Z) '' K) :=
    (isComplete_image_iff hind).mpr hK
  have hwcl : w ∈ closure (((↑) : Z → UniformSpace.Completion Z) '' K) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    have hnot : ¬ {y : Z | dist (y : UniformSpace.Completion Z) w < r} ⊆ Kᶜ := fun hsub =>
      lt_irrefl 0 ((hsupp r hr).trans_le ((measure_mono hsub).trans_eq hνK))
    obtain ⟨y, hy, hyK⟩ := not_subset.mp hnot
    refine ⟨y, ⟨y, not_not.mp hyK, rfl⟩, ?_⟩
    rw [dist_comm]
    exact hy
  rw [hKc.isClosed.closure_eq] at hwcl
  obtain ⟨y, hyK, rfl⟩ := hwcl
  exact ⟨φ, hφ, y, hyK, hind.isInducing.tendsto_nhds_iff.mpr hlim⟩

end MeasureTheory.ProbabilityMeasure

namespace Bamler.MetricFlow.Correspondence
open MeasureTheory.ProbabilityMeasure
variable {ι : Type*} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}

/-- **Journal Claim 9.23.3, first step, in an ambient slice of a correspondence**: let probability
measures `μ_n` on the ambient slice `Z_t` converge in `W₁` to the image of a probability `ρ` on the
flow slice `X^i_t` under its embedding, and let points `z_n ∈ Z_t` be such that, for every radius
`r ∈ (0, r₀]`, the balls `B(z_n, r)` eventually have `μ_n`-mass at least some `m(r) > 0`. Then a
subsequence of `z_n` converges in `Z_t` to the image of a point of `X^i_t`. -/
theorem exists_subseq_tendsto_embedding_of_measure_ball (C : Correspondence.{u, v} F A) (i : ι)
    (t : C.times i)
    {μ : ℕ → ProbabilityMeasure (C.Space ⟨t, C.subset_ambient i t.2⟩)}
    (ρ : ProbabilityMeasure ((F i).Slice ⟨t, C.subset_domain i t.2⟩))
    (hμ : Tendsto (fun n => wassersteinOnePrimal (μ n) (ρ.map (C.embedding i t))) atTop (𝓝 0))
    {z : ℕ → C.Space ⟨t, C.subset_ambient i t.2⟩} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hmass : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ m : ℝ≥0∞, 0 < m ∧ ∀ᶠ n in atTop, m ≤ (μ n : Measure _) (ball (z n) r)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : (F i).Slice ⟨t, C.subset_domain i t.2⟩,
      Tendsto (fun k => z (φ k)) atTop (𝓝 (C.embedding i t x)) := by
  have hK : IsComplete (range (C.embedding i t)) :=
    (C.isometry_embedding i t).isUniformInducing.isComplete_range
  have hνK : ((ρ.map (C.embedding i t) : ProbabilityMeasure _) : Measure _)
      (range (C.embedding i t))ᶜ = 0 := by
    rw [map_apply' _ (C.measurable_embedding i t).aemeasurable
      (C.isClosedEmbedding_embedding i t).isClosed_range.measurableSet.compl,
      preimage_compl, preimage_range, compl_univ, measure_empty]
  obtain ⟨φ, hφ, y, ⟨x, rfl⟩, hlim⟩ :=
    exists_subseq_tendsto_of_measure_ball_of_isComplete hμ hr₀ hmass hK hνK
  exact ⟨φ, hφ, x, hlim⟩

end Bamler.MetricFlow.Correspondence
