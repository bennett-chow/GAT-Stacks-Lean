/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.MarkedApproximations
import RicciFlow.Geometry.Metric.EuclideanCone.LocalSplitting

/-! Passing an overlapping, off-axis family of approximate cone charts to a marked exact chart. -/

noncomputable section

open Filter Set
open scoped Topology

namespace Metric.SplitCone

/-- Transfer the original relations to the fixed limiting cone balls, retaining the second
marked center. The radii D and r stay fixed while all angular and local errors vanish. -/
theorem exists_second_cone_ball_of_link_maps {k : ℕ} {A B : ℕ → Type*} {Z W : Type*}
    [∀ i, MetricSpace (A i)] [∀ i, MetricSpace (B i)] [MetricSpace Z] [MetricSpace W]
    [CompactSpace Z] [CompactSpace W] (x : ∀ i, SplitCone k (A i)) (q : SplitCone k Z)
    {D T r : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r) (hrT : r < T) (hx : ∀ i, dist (x i) vertex ≤ D)
    (f : ∀ i, A i → Z) (g : ∀ i, B i → W) {a b ε : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hfa : ∀ i j l, |dist (f i j) (f i l) - dist j l| ≤ a i)
    (hfn : ∀ i z, ∃ j, dist (f i j) z ≤ a i)
    (hgb : ∀ i j l, |dist (g i j) (g i l) - dist j l| ≤ b i)
    (hgn : ∀ i z, ∃ j, dist (g i j) z ≤ b i)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop (𝓝 0)) (het : Tendsto ε atTop (𝓝 0))
    (hqt : Tendsto (fun i => mapLink (f i) (x i)) atTop (𝓝 q))
    (C : ∀ i, BallCorrespondence (x i) (vertex : SplitCone 0 (B i)) T (ε i)) :
    ∃ e : closedBall q r ≃ᵢ closedBall (EuclideanCone.vertex : EuclideanCone W) r,
      (e ⟨q, mem_closedBall_self hr⟩).val = EuclideanCone.vertex := by
  let S := T + D
  let t := (T - r) / 4
  have ht : 0 < t := by dsimp [t]; linarith
  have hT := hr.trans hrT.le
  have hS : 0 ≤ S := add_nonneg hT hD
  let y i := mapLink (f i) (x i)
  let α i := 3 * (S * a i)
  let β i := 3 * (T * b i)
  let d i := 2 * dist q (y i)
  have hα : Tendsto α atTop (𝓝 0) := by simpa [α] using (hat.const_mul S).const_mul 3
  have hβ : Tendsto β atTop (𝓝 0) := by simpa [β] using (hbt.const_mul T).const_mul 3
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d, y] using ((tendsto_const_nhds (x := q)).dist hqt).const_mul 2
  have hsum : Tendsto (fun i => d i + ((α i + ε i) + β i)) atTop (𝓝 0) := by
    simpa using hd.add ((hα.add het).add hβ)
  apply BallCorrespondence.exists_isometryEquiv_of_eventually hr hsum
  filter_upwards [hα.eventually_lt_const ht, hβ.eventually_lt_const ht,
    het.eventually_lt_const ht, hd.eventually_lt_const ht] with i h₁ h₂ h₃ h₄
  have heq : T = r + 4 * t := by dsimp [t]; ring
  let L := linkCorrespondence k (f i) (ha i) hS (hfa i) (hfn i)
  have hxy : L.rel (x i) (y i) := linkCorrespondence_graph _ _ _ _ _ _
    ((hx i).trans (le_add_of_nonneg_left hT))
  have hy : dist (y i) vertex ≤ D := (dist_mapLink_vertex _ _).trans_le (hx i)
  let O : BallCorrespondence (y i) (x i) T (α i) :=
    (L.recenter hxy (add_le_add_right (hx i) T) (add_le_add_right hy T)).symm
  let N := linkCorrespondence 0 (g i) (hb i) hT (hgb i) (hgn i)
  let J := O.compOn (C i) (r := r + 2 * t) (by linarith) (by linarith)
    (by linarith) (by linarith)
  let J' := J.compOn N (r := r + t) (by linarith) (by linarith)
    (by linarith)
    (by change r + t + β i ≤ r + 2 * t; linarith)
  let K := (BallCorrespondence.moveCenter q (y i) T).compOn J' (r := r) hrT.le
    (by linarith) (by change r + d i ≤ r + t; linarith)
    (by change r + ((α i + ε i) + β i) ≤ T; linarith)
  exact ⟨K.mapRight (zeroIsometry W)⟩

end Metric.SplitCone
