/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRowSelectionProvenance
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityAnchors

/-! # Diagonal selection for tests on prescribed source comparison maps

A chart test can distinguish different embeddings of the same metric row. It is
therefore indexed by the actual outer and inner row numbers. The target and its
outer comparison are fixed before this selection.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry Bamler Bamler.MetricFlowPair
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L (F k))

/-- Preserve any eventual predicate on the actual inner index, even if two rows
have equal metric families and poles but different comparison embeddings. The
indices in the original closed flow are strictly increasing. -/
theorem exists_strict_closed_rows_with_prescribed_index_test
    (test : ℕ → ℕ → Prop) (late : ∀ k, ∀ᶠ i in atTop, test k i)
    (index : ℕ → ℕ → ℕ) (strict : ∀ k, StrictMono (index k)) :
    ∃ D : ClosedTangentSourceRows F P,
      StrictMono (fun k => index k (D.inner k)) ∧ ∀ k, test k (D.inner k) := by
  classical
  choose start after using fun k => eventually_atTop.mp (late k)
  let shift k i := i + start k
  have mono k : StrictMono (shift k) := fun _ _ h => Nat.add_lt_add_right h _
  let R k := (P k).subsequence (shift k) (mono k).tendsto_atTop
  obtain ⟨D,_,rising⟩ := exists_closedTangentSourceRows_with_strict_source_indices F R
    (fun _ _ _ _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
    (fun k => index k ∘ shift k) (fun k => (strict k).comp (mono k))
  let D' : ClosedTangentSourceRows F P := {
    inner := fun k => shift k (D.inner k)
    depth_le := D.depth_le
    entropy := D.entropy
    distance := D.distance }
  exact ⟨D',rising,fun k => after k _ (Nat.le_add_left (start k) (D.inner k))⟩

/-- Keep the selected tangent, its outer subsequence, and its outer correspondence.
A single diagonal of the original closed flow retains the actual selfsimilarity
tests, the limiting unit Nash entropy and the first k prescribed comparison tests
at outer stage k. The latter may inspect the original maps and kernels. -/
theorem ClosedTangentSourceLimit.exists_calibrated_rows_with_prescribed_tests
    (X : ClosedTangentSourceLimit (E := E) (N := N) F L)
    (index : ℕ → ℕ → ℕ) (strict : ∀ k, StrictMono (index k))
    (ε anchor : ℕ → ℝ) (W : ℝ) (pos : ∀ k, 0 < ε k) (vanish : Tendsto ε atTop (𝓝 0))
    (limit : Tendsto anchor atTop (𝓝 W))
    (similar : ∀ k, ∀ᶠ i in atTop, (P k).rowAlmostSelfsimilar i 0 ((P k).pole i) (ε k) 1)
    (nash : ∀ k, Tendsto (P k).unitNashAnchor atTop (𝓝 (anchor k)))
    (test : ℕ → ℕ → ℕ → Prop) (late : ∀ k m, m ≤ k → ∀ᶠ i in atTop, test m k i) :
    ∃ D : ClosedTangentSourceRows F P,
      let Y := X.withRows D
      Y.limit = X.limit ∧ Y.comparison = X.comparison ∧ Y.seq = X.seq ∧
      StrictMono (fun n => index (X.seq n) (D.inner (X.seq n))) ∧
      (∀ n, Y.presentation.rowAlmostSelfsimilar n 0 (Y.presentation.pole n) (ε (X.seq n)) 1) ∧
      Tendsto Y.presentation.unitNashAnchor atTop (𝓝 W) ∧
      ∀ n m, m ≤ X.seq n → test m (X.seq n) (D.inner (X.seq n)) := by
  let tested (k i : ℕ) := (P k).rowAlmostSelfsimilar i 0 ((P k).pole i) (ε k) 1 ∧
    dist ((P k).unitNashAnchor i) (anchor k) < ε k ∧ ∀ m ≤ k, test m k i
  have enough (k : ℕ) : ∀ᶠ i in atTop, tested k i := by
    have finite := (eventually_all_finset (Finset.range (k+1))).mpr
      (fun m hm => late k m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
    filter_upwards [similar k,Metric.tendsto_nhds.mp (nash k) _ (pos k),finite]
      with i good near tests
    exact ⟨good,near,fun m hm => tests m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))⟩
  obtain ⟨D,ordered,rows⟩ := exists_strict_closed_rows_with_prescribed_index_test P
    tested enough index strict
  let Y := X.withRows D
  have near (n : ℕ) : dist (Y.presentation.unitNashAnchor n) (anchor (X.seq n)) < ε (X.seq n) :=
    (rows (X.seq n)).2.1
  refine ⟨D,X.withRows_limit D,X.withRows_comparison D,X.withRows_seq D,
    ordered.comp X.strict,fun n => (rows (X.seq n)).1,?_,fun n => (rows (X.seq n)).2.2⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [(vanish.comp X.strict.tendsto_atTop).eventually (gt_mem_nhds (half_pos hδ)),
    Metric.tendsto_nhds.mp (limit.comp X.strict.tendsto_atTop) _ (half_pos hδ)] with n first last
  exact (dist_triangle (Y.presentation.unitNashAnchor n) (anchor (X.seq n)) W).trans_lt
    (by linarith only [near n,show ε (X.seq n) < δ/2 from first,
      show dist (anchor (X.seq n)) W < δ/2 from last])

end RicciFlow.VolumeDichotomy
