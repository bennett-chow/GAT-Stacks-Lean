/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSourceCompactness
import RicciFlow.VolumeDichotomy.ClosedPresentationPoleRows
import RicciFlow.VolumeDichotomy.TangentGoodTime
import RicciFlow.Bamler.MetricFlow.PairTimewiseProbability
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact

/-! # One time retaining the original inner and outer kernel comparisons -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- A single time retained on an increasing sequence of the prescribed rows,
with strict convergence of the actual distinguished probabilities in the given maps. -/
structure RetainedSliceProbabilityRows {I : Option ℕ → Set ℝ} {A : Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : Correspondence.{u, v} (fun o => (P o).flow) A) (t : ℝ) where
  row : ℕ → ℕ
  strict : StrictMono row
  live : ∀ o : Option ℕ, t ∈ C.times (o.map row)
  convergence : ConvergesWithinOnCompacts (fun o => P (o.map row)) (C.reindex (Option.map row)) {t}
  probability : (C.reindex (Option.map row)).StrictlyConvergesWithin live (fun o =>
    (P (o.map row)).conjugate.probability ⟨t, C.subset_domain (o.map row) (live o)⟩)

/-- Remove the finite initial segment where the retained time may be absent.
Both stages of selection use the prescribed correspondence. -/
theorem retained_probability_rows_of_subsequence {I : Option ℕ → Set ℝ} {A : Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o)) (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (s : ℕ → ℕ) (strict : StrictMono s) {t : ℝ} (domain : t ∈ I none)
    (h : ConvergesWithinOnCompacts (fun o => P (o.map s)) (C.reindex (Option.map s)) {t}) :
    Nonempty (RetainedSliceProbabilityRows P C t) := by
  have window : Icc t t ⊆ I none := by simpa only [Icc_self, singleton_subset_iff] using domain
  obtain ⟨m, after⟩ := eventually_atTop.mp (h t t window).2.1
  let tail (n : ℕ) := n + m
  have mono : StrictMono tail := fun _ _ hi => Nat.add_lt_add_right hi m
  let r := s ∘ tail
  have live : ∀ o : Option ℕ, t ∈ C.times (o.map r) := by
    rintro (_ | n)
    · exact ((after m le_rfl).2 ⟨mem_singleton t, le_rfl, le_rfl⟩).2
    · exact ((after (tail n) (Nat.le_add_left m n)).2 ⟨mem_singleton t, le_rfl, le_rfl⟩).1
  have conv : ConvergesWithinOnCompacts (fun o => P (o.map r)) (C.reindex (Option.map r)) {t} := by
    have sub := h.comp_strictMono mono
    have equal : Option.map s ∘ Option.map tail = Option.map r := by
      funext o
      cases o <;> rfl
    let onRows (f : Option ℕ → Option ℕ) := ConvergesWithinOnCompacts
      (fun o => P (f o)) (C.reindex f) {t}
    exact (congrArg onRows equal).mp sub
  exact ⟨⟨r, strict.comp mono, live, conv,
    conv.strictlyConvergesWithin_probability live (mem_singleton t)⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- A single negative time retains strict convergence in the outer correspondence
and in every original closed presentation. Countably many additional null sets
may specify the excluded physical slice times at the chosen scales. -/
theorem ClosedTangentSourceLimit.exists_common_retained_time_for_all_presentations
    (T : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (bad : ℕ → Set ℝ) (null : ∀ k, volume (bad k) = 0) :
    let outer := varyingFamily (fun n => F (T.seq n)) T.limit
    ∃ t ∈ Ioo (-2 : ℝ) (-1), (∀ k, t ∉ bad k) ∧
      Nonempty (RetainedSliceProbabilityRows outer T.comparison t) ∧
      ∀ k, Nonempty (RetainedSliceProbabilityRows (P k).poleRows (P k).comparison t) := by
  intro outer
  have stage (k : ℕ) : ∃ U : Set ℝ, volume U = 0 ∧
      ∀ t ∈ Iic (0 : ℝ) \ U, Nonempty (RetainedSliceProbabilityRows (P k).poleRows
        (P k).comparison t) := by
    obtain ⟨s, hs, B, _, _, _, zero, _, _, keep⟩ :=
      (P k).converges.exists_subsequence_timewise ordConnected_Iic
    refine ⟨⋂ j, B j, zero, ?_⟩
    intro t ht
    apply retained_probability_rows_of_subsequence (P k).poleRows (P k).comparison s hs ht.1
    simpa only [empty_union] using keep t ht
  choose U negligible survives using stage
  have interval : Ioo (-2 : ℝ) (-1) ⊆ Iic (0 : ℝ) := fun _ h => h.2.le.trans (by norm_num)
  obtain ⟨s, hs, t, band, neg, avoids, cv⟩ := exists_negative_retained_time_avoiding_null
    outer T.comparison ordConnected_Iic T.converges (fun k => U k ∪ bad k)
    (fun k => measure_union_null (negligible k) (null k)) (by norm_num) (by norm_num) interval
  exact ⟨t, band, fun k h => avoids k (Or.inr h),
    retained_probability_rows_of_subsequence outer T.comparison s hs neg.le cv,
    fun k => survives k t ⟨neg.le, fun h => avoids k (Or.inl h)⟩⟩

end RicciFlow.VolumeDichotomy
