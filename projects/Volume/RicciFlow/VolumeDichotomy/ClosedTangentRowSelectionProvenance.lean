/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSourceProvenance

/-! # Selecting tested closed rows with strictly increasing original indices

The source-index map may depend on the outer scale. Selection controls its
value, rather than merely making the unrelated local row numbers increase.
The one resulting diagonal is retained by the actual chosen tangent.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Eventual row tests, native entropy and every compact comparison window
can be selected together with strictly increasing original source indices.
Local row numbers alone need not order those original indices. -/
theorem exists_closedTangentSourceRows_with_strict_source_indices {L : ℝ}
    (F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (test : ℕ → (d : ℕ) → (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) →
      IsRicciFlowOn g (closedPoleSlab d 0 (le_refl 0)).carrier → N → Prop)
    (htest : ∀ k, ∀ᶠ i in atTop, test k ((P k).depth i) ((P k).metric i)
      ((P k).ricciFlow i) ((P k).pole i))
    (sourceIndex : ℕ → ℕ → ℕ) (hsource : ∀ k, StrictMono (sourceIndex k)) :
    ∃ D : ClosedTangentSourceRows F P,
      (∀ k, test k ((P k).depth (D.inner k)) ((P k).metric (D.inner k))
        ((P k).ricciFlow (D.inner k)) ((P k).pole (D.inner k))) ∧
      StrictMono (fun k => sourceIndex k (D.inner k)) := by
  classical
  let good (k j : ℕ) : Prop := ∃ hd : k ≤ (P k).depth j,
    L ≤ pointedNashEntropy ((P k).metric j)
      (heatKernelOverOfLocallySmooth ((P k).metric j) ordConnected_Icc
        ((P k).ricciFlow j).locallySmooth) (0 - 1) 0 ((P k).pole j) ∧
    fDistance ((closedPresentationRow (P k) j).restrict
      (closedPresentationRow_window (P k) hd))
      ((F k).restrict (closedPresentationIntegerWindow_subset k)) ∅ <
        closedPresentationDiagonalError k ∧
    test k ((P k).depth j) ((P k).metric j) ((P k).ricciFlow j) ((P k).pole j)
  have hgood (k : ℕ) : ∀ᶠ j in atTop, good k j := by
    have hw := closedPresentationIntegerWindow_subset k
    have H := (P k).converges (-((k : ℝ) + 1)) 0 hw
    filter_upwards [H.2.1, H.2.2.eventually_lt_const (closedPresentationDiagonalError_pos k),
      (P k).entropy, (P k).depth_tendsto.eventually (eventually_ge_atTop k), htest k]
      with j hdom hsmall hent hdepth ht
    refine ⟨hdepth, hent, ?_, ht⟩
    have hd := fDistance_restrict_le_fDistanceWithin (J := ∅)
      (varyingFamily (fun j => closedPresentationRow (P k) j) (F k))
      (P k).comparison j hdom.1 hw H.1
    simpa only [empty_inter] using! hd.trans_lt hsmall
  have hnext (k previous : ℕ) : ∃ j, good k j ∧ previous < sourceIndex k j := by
    have hlarge : ∀ᶠ j in atTop, good k j ∧ previous < sourceIndex k j := by
      filter_upwards [hgood k, eventually_gt_atTop previous] with j hj hprev
      exact ⟨hj, hprev.trans_le ((hsource k).id_le j)⟩
    exact hlarge.exists
  choose next hnext using hnext
  let j : ℕ → ℕ := Nat.rec (next 0 0)
    (fun k last => next (k + 1) (sourceIndex k last))
  have hj (k : ℕ) : good k (j k) := by
    cases k with
    | zero => exact (hnext 0 0).1
    | succ k => exact (hnext (k + 1) (sourceIndex k (j k))).1
  have hstrict : StrictMono (fun k => sourceIndex k (j k)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (hnext (k + 1) (sourceIndex k (j k))).2
  choose hd hent hdist htested using hj
  let D : ClosedTangentSourceRows F P := {
    inner := j
    depth_le := hd
    entropy := hent
    distance := hdist }
  exact ⟨D, htested, hstrict⟩

/-- A single chosen tangent retains the tested literal diagonal rows and a
strict original source subsequence. Its outer target and original comparison
are the ones selected by native compactness, and its closed comparison is the
one actually chosen for those same supplied rows. -/
theorem exists_closedTangentSourceLimit_with_strict_original_rows {L : ℝ}
    (F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))
    (test : ℕ → (d : ℕ) → (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) →
      IsRicciFlowOn g (closedPoleSlab d 0 (le_refl 0)).carrier → N → Prop)
    (htest : ∀ k, ∀ᶠ i in atTop, test k ((P k).depth i) ((P k).metric i)
      ((P k).ricciFlow i) ((P k).pole i))
    (sourceIndex : ℕ → ℕ → ℕ) (hsource : ∀ k, StrictMono (sourceIndex k)) :
    ∃ D : ClosedTangentSourceRows F P,
      ∃ X : ClosedTangentSourceLimitWithRows F P D,
        StrictMono (fun n => sourceIndex (X.seq n) (D.inner (X.seq n))) ∧
        ∀ n, test (X.seq n) (X.presentation.depth n) (X.presentation.metric n)
          (X.presentation.ricciFlow n) (X.presentation.pole n) := by
  obtain ⟨D, hgood, hindices⟩ := exists_closedTangentSourceRows_with_strict_source_indices
    F P test htest sourceIndex hsource
  obtain ⟨X⟩ := exists_closedTangentSourceLimit F P
  exact ⟨D, X.withRows D, hindices.comp X.strict, fun n => hgood (X.seq n)⟩

end RicciFlow.VolumeDichotomy
