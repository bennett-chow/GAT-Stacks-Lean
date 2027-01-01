/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactJets

/-! # A finite atlas with room to localize -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Choose all charts from the original atlas. The tripled closed
balls still belong to their coordinate targets. -/
def nativeBallAtlasContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] (M : Type*) [TopologicalSpace M]
    [ChartedSpace E M] [CompactSpace M],
    ∃ (N : ℕ) (x : Fin N → M) (r : Fin N → ℝ),
      let c := fun i => chartAt E (x i)
      (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) ∧
      ∀ y : M, ∃ i z, z ∈ Metric.ball (c i (x i)) (r i) ∧ (c i).symm z = y

/-- Shrink once by four, then take a finite subcover of the
original manifold. No new topology is put on the source. -/
theorem native_ball_atlas : nativeBallAtlasContract := by
  classical
  intro E _ M _ _ _
  let c (x : M) := chartAt E x
  have he (x : M) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (c x x) (3 * r) ⊆ (c x).target := by
    have hx := (c x).map_source (mem_chart_source E x)
    obtain ⟨R, hr, hb⟩ := Metric.mem_nhds_iff.mp ((c x).open_target.mem_nhds hx)
    exact ⟨R / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hb⟩
  choose r hr hb using he
  let U (x : M) := (c x).source ∩ (c x) ⁻¹' Metric.ball (c x x) (r x)
  have hu : ∀ x, IsOpen (U x) := fun x => (c x).isOpen_inter_preimage Metric.isOpen_ball
  have hc : univ ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_chart_source E x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hu hc
  let e := (Fintype.equivFin (↥s)).symm
  let X (i : Fin (Fintype.card (↥s))) := (e i).val
  refine ⟨_, X, fun i => r (X i), fun i => ⟨hr _, hb _⟩, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hs (mem_univ y))
  obtain ⟨h, hy⟩ := mem_iUnion.mp hx
  obtain ⟨i, hi⟩ := e.surjective ⟨x, h⟩
  have hi' : X i = x := congrArg Subtype.val hi
  refine ⟨i, c x y, ?_, ?_⟩
  · dsimp only
    rw [hi']
    exact hy.2
  · dsimp only
    rw [hi']
    exact (c x).left_inv hy.1

end DifferentialGeometry.PDE.RicciFlow
end
