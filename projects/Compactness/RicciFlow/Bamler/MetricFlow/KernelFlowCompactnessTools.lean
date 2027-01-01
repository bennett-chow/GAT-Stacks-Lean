/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelRowTimewiseLimit
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact
import RicciFlow.Bamler.MetricFlow.ConjugateFlowTimewise
import RicciFlow.MeasureTheory.MetricVariance.WeakConvergence
import RicciFlow.MeasureTheory.MetricVariance.FirstMoment
/-! # Tools for the compactness of sequences of points
Auxiliary statements for journal Theorem 6.20: tails of sequences, subsequences of compositions,
the ball mass of a probability within a bounded first moment of a point (Markov), finite first
moments from finite variance, and lower semicontinuity of variance along embedded probabilities
converging in an arbitrary ambient.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
noncomputable section

namespace Filter

/-- A property holding eventually along the tail shifted by `N` holds eventually. -/
theorem eventually_of_eventually_add {Q : ℕ → Prop} (N : ℕ)
    (h : ∀ᶠ n in atTop, Q (n + N)) : ∀ᶠ m in atTop, Q m := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨n₀ + N, fun m hm => ?_⟩
  have h := hn₀ (m - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega : N ≤ m)] at h
end Filter

namespace MeasureTheory.ProbabilityMeasure

/-- Markov's inequality for a point mass: a probability within primal transport distance `D`
of a point mass carries at least half of its mass in the ball of radius `2 max D 0 + 1`. -/
theorem inv_two_le_measure_ball_of_wassersteinOnePrimal_dirac_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (x : X)
    (μ : ProbabilityMeasure X) {D : ℝ}
    (h : wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure μ ≤ ENNReal.ofReal D) :
    2⁻¹ ≤ (μ : Measure X) (Metric.ball x (2 * max D 0 + 1)) := by
  rw [wassersteinOnePrimal_dirac] at h
  set R : ℝ := 2 * max D 0 + 1 with hR_def
  have hR : 0 < R := by positivity
  have hsub : (Metric.ball x R)ᶜ ⊆ {y | ENNReal.ofReal R ≤ edist x y} := by
    intro y hy
    have hy' : R ≤ dist y x := not_lt.mp hy
    change ENNReal.ofReal R ≤ edist x y
    rw [edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal hy'
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := (μ : Measure X))
    (f := fun y => edist x y) (by fun_prop) (ENNReal.ofReal R)
  have hmono : ENNReal.ofReal R * (μ : Measure X) (Metric.ball x R)ᶜ ≤
      ENNReal.ofReal R * (μ : Measure X) {y | ENNReal.ofReal R ≤ edist x y} := by
    gcongr
  have htail : ENNReal.ofReal R * (μ : Measure X) (Metric.ball x R)ᶜ ≤
      ENNReal.ofReal (max D 0) :=
    hmono.trans (hmarkov.trans (h.trans (ENNReal.ofReal_le_ofReal (le_max_left D 0))))
  have hhalf : (μ : Measure X) (Metric.ball x R)ᶜ ≤ 2⁻¹ := by
    have hR0 : ENNReal.ofReal R ≠ 0 := (ENNReal.ofReal_pos.mpr hR).ne'
    have hle : (μ : Measure X) (Metric.ball x R)ᶜ ≤
        ENNReal.ofReal (max D 0) / ENNReal.ofReal R := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hR0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact htail
    refine hle.trans ?_
    rw [← ENNReal.ofReal_div_of_pos hR, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hR, hR_def]
    have := le_max_right D 0
    nlinarith
  rw [← ENNReal.one_sub_inv_two]
  refine tsub_le_iff_right.mpr ?_
  calc (1 : ℝ≥0∞) = (μ : Measure X) (Metric.ball x R) + (μ : Measure X) (Metric.ball x R)ᶜ := by
        rw [measure_add_measure_compl measurableSet_ball, measure_univ]
    _ ≤ _ := add_le_add le_rfl hhalf

/-- Finite variance gives a point at finite primal transport distance. -/
theorem exists_wassersteinOnePrimal_dirac_ne_top_of_metricVariance_ne_top {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (ρ : ProbabilityMeasure X) (hρ : metricVariance (ρ : Measure X) (ρ : Measure X) ≠ ∞) :
    ∃ x₀ : X, wassersteinOnePrimal ρ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ := by
  obtain ⟨x₀⟩ := ρ.nonempty
  refine ⟨x₀, ?_⟩
  rw [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac]
  simpa only [edist_comm] using lintegral_edist_ne_top_of_metricVariance_self_ne_top
    (ρ : Measure X) hρ x₀
end MeasureTheory.ProbabilityMeasure

namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- Lower semicontinuity of variance along embedded probabilities: if the embedded
probabilities at a time embedded for every flow converge in the ambient primal transport
distance along a sequence of indices, an eventual variance bound passes to the limit. -/
theorem metricVariance_le_of_tendsto_wassersteinOnePrimal_map (C : Correspondence.{u, v} F A)
    {T : ℝ} (hT : ∀ o, T ∈ C.times o) (φ : ℕ → ℕ)
    (α : ∀ k, ProbabilityMeasure ((F (some (φ k))).Slice ⟨T, C.subset_domain _ (hT _)⟩))
    (ρ : ProbabilityMeasure ((F none).Slice ⟨T, C.subset_domain none (hT none)⟩))
    (hW : Tendsto (fun k => wassersteinOnePrimal
      ((α k).map (C.embedding (some (φ k)) ⟨T, hT _⟩))
      (ρ.map (C.embedding none ⟨T, hT none⟩))) atTop (𝓝 0))
    {c : ℝ≥0∞} (hc : ∀ᶠ k in atTop, metricVariance
      (α k : Measure ((F (some (φ k))).Slice ⟨T, C.subset_domain _ (hT _)⟩))
      (α k : Measure ((F (some (φ k))).Slice ⟨T, C.subset_domain _ (hT _)⟩)) ≤ c) :
    metricVariance (ρ : Measure ((F none).Slice ⟨T, C.subset_domain none (hT none)⟩))
      (ρ : Measure ((F none).Slice ⟨T, C.subset_domain none (hT none)⟩)) ≤ c := by
  classical
  let X : Option ℕ → Type u := fun o => (F o).Slice ⟨T, C.subset_domain o (hT o)⟩
  let φe : ∀ o, X o → C.Space ⟨T, C.subset_ambient none (hT none)⟩ :=
    fun o => C.embedding o ⟨T, hT o⟩
  have hφ (o : Option ℕ) : Isometry (φe o) := C.isometry_embedding o ⟨T, hT o⟩
  have : SeparableSpace (PolishEnvelope φe) :=
    separableSpace_polishEnvelope φe fun o => (hφ o).continuous
  let ψ := envelopeMap φe
  have hψ (o : Option ℕ) : Isometry (ψ o) := isometry_envelopeMap φe hφ o
  let β (k : ℕ) : ProbabilityMeasure (PolishEnvelope φe) := (α k).map (ψ (some (φ k)))
  let β₀ : ProbabilityMeasure (PolishEnvelope φe) := ρ.map (ψ none)
  have hβ : Tendsto (fun k => wassersteinOnePrimal (β k) β₀) atTop (𝓝 0) :=
    hW.congr fun k => (wassersteinOnePrimal_map_envelopeMap φe hφ _ _).symm
  have hβw : Tendsto β atTop (𝓝 β₀) := tendsto_of_wassersteinOnePrimal_tendsto_zero hβ
  have hvar := metricVariance_le_of_tendsto hβw hβw (hc.mono fun k hk => by
    change metricVariance (((α k : Measure (X (some (φ k)))).map (ψ (some (φ k)))))
      ((α k : Measure (X (some (φ k)))).map (ψ (some (φ k)))) ≤ c
    rwa [metricVariance_map_isometry _ _ (hψ _)])
  change metricVariance ((ρ : Measure (X none)).map (ψ none))
    ((ρ : Measure (X none)).map (ψ none)) ≤ c at hvar
  rwa [metricVariance_map_isometry _ _ (hψ _)] at hvar

/-- Convergence of conjugate heat flows within a time restriction of a reindexed
correspondence along the tail `n ↦ κ (n + N)` gives the same convergence along `κ`, for flows
and truncations reindexed from the original family. -/
theorem ConjugateFlowConvergesWithin.of_reindex_add (C : Correspondence.{u, v} F A)
    {B : Set ℝ} (hB : B ⊆ A) {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ I o)
    (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow) {κ : ℕ → ℕ} {J : Set ℝ} (N : ℕ)
    (h : ConjugateFlowConvergesWithin ((C.reindex (Option.map fun n => κ (n + N))).restrictTime hB)
      (fun o => S (o.map fun n => κ (n + N))) (fun _ => hS _)
      (fun o => μ (o.map fun n => κ (n + N))) J) :
    ConjugateFlowConvergesWithin ((C.reindex (Option.map κ)).restrictTime hB)
      (fun o => S (o.map κ)) (fun _ => hS _) (fun o => μ (o.map κ)) J := by
  obtain ⟨hJ0, hJn, E, hE, hgood, hvol, hW⟩ := h
  refine ⟨hJ0, eventually_of_eventually_add N hJn, fun m => E (m - N), fun m => hE (m - N),
    eventually_of_eventually_add N ?_, hvol.comp (tendsto_sub_atTop_nat N), fun ε hε =>
      eventually_of_eventually_add N ?_⟩
  · filter_upwards [hgood] with n hn
    rw [Nat.add_sub_cancel]
    exact hn
  · filter_upwards [hW ε hε] with n hn
    rw [Nat.add_sub_cancel]
    exact hn
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A L : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Convergence on compact time-intervals along a sequence of indices passes to every
subsequence, written as one composite sequence of the original indices. -/
theorem ConvergesWithinOnCompacts.comp_tendsto {f g : ℕ → ℕ}
    (h : ConvergesWithinOnCompacts (fun o => P (o.map f)) (C.reindex (Option.map f)) L)
    (hg : Tendsto g atTop atTop) :
    ConvergesWithinOnCompacts (fun o => P (o.map fun n => f (g n)))
      (C.reindex (Option.map fun n => f (g n))) L := by
  intro a b hab
  obtain ⟨h1, h2, h3⟩ := h a b hab
  refine ⟨h1, hg.eventually h2, (h3.comp hg).congr fun n => ?_⟩
  exact (fDistanceWithin_reindex (C := C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A))
    (Option.map f) (a := some (g n)) (b := none)).trans
    (fDistanceWithin_reindex (C := C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A))
      (Option.map fun n => f (g n)) (a := some n) (b := none)).symm
end Bamler.MetricFlowPair
