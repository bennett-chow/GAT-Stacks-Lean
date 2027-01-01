/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartMetric
import RicciFlow.VolumeDichotomy.ClosedRegularCompactInverseOverlap
import RicciFlow.VolumeDichotomy.ClosedSliceTransitionPullback

/-! # Fixed-domain transition maps on an original ancient slice

On a precompact overlap the inverse charts on the original closed rows give
one sequence of local isometries. Their coordinate observations converge
uniformly on the same domain for all accuracies. This is the zeroth-order
part of the proof of Bamler II, Theorem `Thm_smooth_convergence`, claim
`Cl_psi_x1_psi_x2_smooth_conv` in the arXiv v2 source.
-/

noncomputable section

open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A fixed precompact set of the first chart lies in the range of the
second chart on one tail. The unique transition realizes the same physical
point in both charts and is an isometry of the two pulled row metrics.
Every pair of compatible coordinate observations converges uniformly there. -/
theorem original_strict_past_transitions_on_precompact_overlap (σ : ℕ → ℕ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ A.lim.times) (hb : t ∈ B.lim.times)
    (U : Opens A.lim.Carrier) (V : Opens B.lim.Carrier) [Nonempty U] [Nonempty V]
    (S : Set A.lim.Carrier) (hS : IsCompact S) (hU : (U : Set A.lim.Carrier) ⊆ S)
    (overlap : ∀ p ∈ S, ∃ q ∈ V, A.lim.toSpaceTime (p, ⟨t, ha⟩) =
      B.lim.toSpaceTime (q, ⟨t, hb⟩)) :
    ∃ o : ℕ, ∃ (htA : ∀ k, t ∈ (A.chart (k+o)).times)
      (htB : ∀ k, t ∈ (B.chart (k+o)).times) (φ : ℕ → U → V),
      let a (k : ℕ) (x : U) : N :=
        ((A.chart (k+o)).slice ⟨t, htA k⟩ (A.toCarrier (k+o) x.val)).val
      let b (k : ℕ) (y : V) : N :=
        ((B.chart (k+o)).slice ⟨t, htB k⟩ (B.toCarrier (k+o) y.val)).val
      (∀ k, ∃ da : IsLocalDiffeomorph (𝓡 A.lim.dim) 𝓘(ℝ, E) ∞ (a k),
        ∃ db : IsLocalDiffeomorph (𝓡 B.lim.dim) 𝓘(ℝ, E) ∞ (b k),
        ∃ dφ : IsLocalDiffeomorph (𝓡 A.lim.dim) (𝓡 B.lim.dim) ∞ (φ k),
          b k ∘ φ k = a k ∧ localPullMetric (localPullMetric (P.metric (σ (k+o)) t) (b k) db)
            (φ k) dφ = localPullMetric (P.metric (σ (k+o)) t) (a k) da) ∧
      (∀ {Z : Type v} [PseudoMetricSpace Z] (f : A.lim.Carrier → Z) (g : B.lim.Carrier → Z),
        ContinuousOn f S → ContinuousOn g V →
        (∀ p ∈ S, ∀ q ∈ V, A.lim.toSpaceTime (p, ⟨t, ha⟩) =
          B.lim.toSpaceTime (q, ⟨t, hb⟩) → f p = g q) →
        TendstoUniformly (fun k (x : U) => g (φ k x).val) (fun x : U => f x.val) atTop) := by
  classical
  have cover := closedRegularSlice_eventually_compact_inverse_overlap A B t ha hb S hS V
    (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) continuousOn_const continuousOn_const
    (fun p hp => (overlap p hp).imp fun q hq => ⟨hq.1, hq.2, rfl⟩) 1 zero_lt_one
  obtain ⟨o, ho⟩ := eventually_atTop.mp (((P.original_strict_past_physical_pullback_metric σ A).and
    (P.original_strict_past_physical_pullback_metric σ B)).and cover)
  let row (k : ℕ) := ho (k+o) (Nat.le_add_left o k)
  let htA (k : ℕ) := (((row k).1.1.choose_spec) t ha).choose
  let htB (k : ℕ) := (((row k).1.2.choose_spec) t hb).choose
  let a (k : ℕ) (x : U) : N := ((A.chart (k+o)).slice ⟨t, htA k⟩ (A.toCarrier (k+o) x.val)).val
  let b (k : ℕ) (y : V) : N := ((B.chart (k+o)).slice ⟨t, htB k⟩ (B.toCarrier (k+o) y.val)).val
  have arow (k : ℕ) := (((row k).1.1.choose_spec t ha).choose_spec U)
  have brow (k : ℕ) := (((row k).1.2.choose_spec t hb).choose_spec V)
  have covers (k : ℕ) : range (a k) ⊆ range (b k) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨q, _, _, hq, he, _⟩ := (row k).2 x.val (hU x.property)
    exact ⟨⟨q,hq⟩, (congrArg (fun z : (P.originalOpenPairs (some (σ (k+o)))).flow.SpaceTime =>
      z.point.val) he).symm⟩
  choose φ dφ comm _ pull using fun k => closedSlice_exists_isometric_transition (a k) (b k)
    (arow k).choose (brow k).choose (brow k).choose_spec.1 (covers k)
  refine ⟨o, htA, htB, φ, fun k => ⟨(arow k).choose, (brow k).choose,
    dφ k, comm k, pull k _⟩, ?_⟩
  intro Z _ f g hf hg agree
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have close := closedRegularSlice_eventually_compact_inverse_overlap A B t ha hb S hS V f g hf hg
    (fun p hp => (overlap p hp).imp fun q hq => ⟨hq.1, hq.2, agree p hp q hq.1 hq.2⟩) ε hε
  filter_upwards [(tendsto_add_atTop_nat o).eventually close] with k hnear x
  obtain ⟨q, _, _, hq, he, heps⟩ := hnear x.val (hU x.property)
  have phys : a k x = b k ⟨q, hq⟩ :=
    congrArg (fun z : (P.originalOpenPairs (some (σ (k+o)))).flow.SpaceTime => z.point.val) he
  have unique : φ k x = ⟨q,hq⟩ := (brow k).choose_spec.1 ((congrFun (comm k) x).trans phys)
  simpa only [unique] using heps

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
