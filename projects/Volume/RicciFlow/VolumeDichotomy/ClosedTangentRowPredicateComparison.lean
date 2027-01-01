/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRowPredicate

/-! # Preserving row predicates and their chosen complete comparison -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Eventual tests of the actual ordinary closed rows survive on the same
selected outer limit. The test may depend on the outer index, integer depth,
metric family, Ricci-flow witness and pole, so conjunctions retain their exact
shared geometry and native kernels. Completeness and separability belong to
the very closed-row comparison chosen by `withRows D`; its maps are retained. -/
theorem exists_closedTangentSourceLimit_with_row_predicate_and_closed_comparison {L : ℝ}
    (F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (test : ℕ → (d : ℕ) → (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) →
      IsRicciFlowOn g (closedPoleSlab d 0 (le_refl 0)).carrier → N → Prop)
    (h : ∀ k, ∀ᶠ i in atTop, test k ((P k).depth i) ((P k).metric i)
      ((P k).ricciFlow i) ((P k).pole i)) :
    ∃ X : ClosedTangentSourceLimit (E := E) (N := N) F L,
      (∀ t, CompleteSpace (X.presentation.comparison.Space t)) ∧
        (∀ t, SeparableSpace (X.presentation.comparison.Space t)) ∧
          ∀ n, test (X.seq n) (X.presentation.depth n) (X.presentation.metric n)
        (X.presentation.ricciFlow n) (X.presentation.pole n) := by
  classical
  choose j hj using fun k => eventually_atTop.mp (h k)
  let R k := (P k).subsequence (fun i : ℕ => i + j k)
    ((show StrictMono (fun i : ℕ => i + j k) from
      fun _ _ hi => Nat.add_lt_add_right hi _).tendsto_atTop)
  have hgood (k i : ℕ) : test k ((R k).depth i) ((R k).metric i)
      ((R k).ricciFlow i) ((R k).pole i) :=
    hj k (i+j k) (Nat.le_add_left (j k) i)
  obtain ⟨D⟩ := exists_closedTangentSourceRows F R
  obtain ⟨X⟩ := exists_closedTangentSourceLimit F R
  let Y := X.withRows D
  refine ⟨Y.toClosedTangentSourceLimit, Y.presentation_complete, Y.presentation_separable, ?_⟩
  exact fun n => hgood (X.seq n) (D.inner (X.seq n))

end RicciFlow.VolumeDichotomy
