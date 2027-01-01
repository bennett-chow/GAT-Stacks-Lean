/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.IntrinsicLimit
import RicciFlow.Bamler.MetricFlow.PairVaryingConullLimit
import RicciFlow.Bamler.MetricFlow.PairConullRestriction

/-!
# Journal Theorem 8.3 with concentration of the limit derived

Journal Theorem 8.3 (Bamler, Invent. Math. 233 (2023), p. 1237) is stated in
`MetricFlowPair.ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic` with `H`-concentration of
every flow, the limit included, which is the natural reading of the printed statement. This
module gives the variant that assumes concentration of the SOURCE flows only and derives it for
the limit up to a null set of times, when the ambient slices of the correspondence are separable.

* `ConvergesWithinOnCompacts.exists_conull_isHConcentrated`: the compact-interval analogue of
  `ConvergesWithin.exists_conull_isHConcentrated`: after the time-wise subsequence of journal
  Lemma 6.3, the limit flow restricted to the conull set of time-wise times is `H`-concentrated
  (by `ConvergesWithinOnCompacts.kernel_variance_le`).
* `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable`: journal Theorem 8.3 with
  concentration assumed for `i ∈ ℕ` only, without a moment hypothesis. The limit pair is replaced
  by its conull time restriction `conullRestrict`, an almost-always isometric concentrated
  representative; the convergence transports to it (`ConvergesWithinOnCompacts.transportLimit`),
  the theorem applies, and intrinsicness passes back because the slices are the same at the
  retained times.
* `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable_of_hmom` (deprecated): the first
  form of the variant, with the moment hypothesis `hmom` of
  `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_hmom`, as a thin corollary.

The separability of the ambient slices is an added hypothesis of this variant (it is needed by
the repository's kernel-variance stability, `Correspondence.kernel_variance_le_of_tendsto_within`).
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v

namespace Bamler.MetricFlowPair

open MetricFlow

variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Convergence on compact time-intervals over an interval limit domain, with separable ambient
slices and `H`-concentrated source flows, makes the limit flow `H`-concentrated on a conull set
of its actual times: the compact-interval analogue of
`ConvergesWithin.exists_conull_isHConcentrated`. -/
theorem ConvergesWithinOnCompacts.exists_conull_isHConcentrated [∀ t, SeparableSpace (C.Space t)]
    (hI : (I none).OrdConnected) (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ n, (P (some n)).flow.IsHConcentrated H) :
    ∃ G : Set ℝ, ∃ hG : G ⊆ (P none).times,
      volume (I none \ G) = 0 ∧ ((P none).flow.restrict hG).IsHConcentrated H := by
  obtain ⟨κ, -, E, hanti, -, -, hnull, -, hconvN, -⟩ := h.exists_subsequence_timewise hI
  have : ∀ t, SeparableSpace ((C.reindex (Option.map κ)).Space t) :=
    fun t => inferInstanceAs (SeparableSpace (C.Space t))
  have hGtimes : I none \ ⋂ N, E N ⊆ (P none).times := by
    intro t ht
    obtain ⟨N, hN⟩ : ∃ N, t ∉ E N := by simpa only [mem_iInter, not_forall] using ht.2
    have hwin : Icc t t ⊆ I none := by
      rw [Icc_self]
      exact singleton_subset_iff.2 ht.1
    obtain ⟨n, hn⟩ := ((hconvN N) t t hwin).2.1.exists
    exact (C.reindex (Option.map κ)).subset_domain none (hn.2 ⟨⟨ht.1, hN⟩, le_rfl, le_rfl⟩).2
  refine ⟨I none \ ⋂ N, E N, hGtimes, measure_mono_null (fun t ht => ?_) hnull, ?_⟩
  · by_contra hnot
    exact ht.2 ⟨ht.1, hnot⟩
  · intro s t hst x y
    obtain ⟨M₁, hM₁⟩ : ∃ M, (s : ℝ) ∉ E M := by
      simpa only [mem_iInter, not_forall] using s.2.2
    obtain ⟨M₂, hM₂⟩ : ∃ M, (t : ℝ) ∉ E M := by
      simpa only [mem_iInter, not_forall] using t.2.2
    have hs : (s : ℝ) ∈ I none \ E (max M₁ M₂) :=
      ⟨s.2.1, fun hb => hM₁ (hanti (le_max_left M₁ M₂) hb)⟩
    have ht : (t : ℝ) ∈ I none \ E (max M₁ M₂) :=
      ⟨t.2.1, fun hb => hM₂ (hanti (le_max_right M₁ M₂) hb)⟩
    exact ConvergesWithinOnCompacts.kernel_variance_le (I := fun o => I (o.map κ))
      (P := fun o => P (o.map κ)) hI (hconvN (max M₁ M₂)) (fun n => hH (κ n))
      ⟨s, hGtimes s.2⟩ ⟨t, hGtimes t.2⟩ hs ht hst x y

/-- **Journal Theorem 8.3 with concentration of the limit derived**, without a moment
hypothesis. Let metric flow pairs over an interval limit domain converge within a correspondence
with separable ambient slices, on compact time-intervals, the SOURCE flows being `H`-concentrated
and almost always intrinsic. Then the limit flow is almost always intrinsic. Concentration of the
limit holds on a conull set of times (`ConvergesWithinOnCompacts.exists_conull_isHConcentrated`),
and `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic` applies to the conull restriction of the
limit pair. This statement had the name
`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable'` (now a deprecated alias); the
first form, with the moment hypothesis `hmom`, is
`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable_of_hmom`. -/
theorem ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable
    [∀ t, SeparableSpace (C.Space t)] (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) {H : ℝ≥0} (hH : ∀ n, (P (some n)).flow.IsHConcentrated H)
    (hint : ∀ n, (P (some n)).flow.IsAlmostAlwaysIntrinsic) :
    (P none).flow.IsAlmostAlwaysIntrinsic := by
  obtain ⟨G, hG, hnull, hconc⟩ := h.exists_conull_isHConcentrated hI hH
  let Q := (P none).conullRestrict hG hnull
  let e := (P none).conullRestrictIsometry hG hnull
  have h' : ConvergesWithinOnCompacts (withLimit P Q) (MetricFlowPair.transportLimit C e) ∅ :=
    (h.mono (empty_subset J)).transportLimit e (empty_subset _)
  have hH' : ∀ o, (withLimit P Q o).flow.IsHConcentrated H := fun o =>
    match o with
    | none => hconc
    | some n => hH n
  have hQ : Q.flow.IsAlmostAlwaysIntrinsic :=
    h'.isAlmostAlwaysIntrinsic hI hH' fun n => hint n
  refine measure_mono_null ?_ (measure_union_null hQ hnull)
  rintro _ ⟨t, ht, rfl⟩
  by_cases htG : (t : ℝ) ∈ G
  · exact Or.inl ⟨⟨t, htG⟩, ht, rfl⟩
  · exact Or.inr ⟨(P none).subset t.2, htG⟩

/-- **Journal Theorem 8.3 with concentration of the limit derived, with an added moment
hypothesis** (deprecated): the first form of the variant, formerly
`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable`, which assumes that the
distinguished probability of the limit pair has finite first moment at almost every time. It is
`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable`: the moment hypothesis `hmom` is
not needed, and is kept only so that the statement is unchanged. -/
@[deprecated ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable +typeChanged
  (since := "2026-10-31")]
theorem ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable_of_hmom
    [∀ t, SeparableSpace (C.Space t)] (h : ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) {H : ℝ≥0} (hH : ∀ n, (P (some n)).flow.IsHConcentrated H)
    (hint : ∀ n, (P (some n)).flow.IsAlmostAlwaysIntrinsic)
    (hmom : volume (Subtype.val '' {t : (P none).times | ∀ x₀ : (P none).flow.Slice t,
      wassersteinOnePrimal ((P none).conjugate.probability t)
        (Measure.dirac x₀).toProbabilityMeasure = ∞}) = 0) :
    (P none).flow.IsAlmostAlwaysIntrinsic :=
  have _ := hmom
  h.isAlmostAlwaysIntrinsic_of_separable hI hH hint

end Bamler.MetricFlowPair
