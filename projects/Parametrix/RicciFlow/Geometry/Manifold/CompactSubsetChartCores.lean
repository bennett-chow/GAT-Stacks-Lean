/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CompactChartDerivatives
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic.Linarith

/-! # Finite actual coordinate cores covering a compact subset -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace ChartedSpace
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [IsManifold I ∞ M] in
/-- A compact subset has finitely many compact preferred coordinate cores,
subordinate to independently chosen open neighborhoods of its points.
The interiors of those cores cover the entire original compact subset. -/
theorem exists_subordinate_compact_chart_cores
    {C : Set M} (hC : IsCompact C) (V : C → Set M)
    (hV : ∀ p, IsOpen (V p)) (hpV : ∀ p : C, p.1 ∈ V p) :
    ∃ t : Finset C, ∃ K : C → Set E,
      (∀ p, IsCompact (K p) ∧ K p ⊆ (extChartAt I p.1).target ∧
        MapsTo (extChartAt I p.1).symm (K p) (V p)) ∧
      ∀ q ∈ C, ∃ p ∈ t, q ∈ (extChartAt I p.1).source ∧
        extChartAt I p.1 q ∈ interior (K p) := by
  classical
  have hlocal (p : C) : ∃ r > 0,
      Metric.closedBall (extChartAt I p.1 p.1) r ⊆
        (extChartAt I p.1).target ∩ (extChartAt I p.1).symm ⁻¹' V p := by
    have hopen : IsOpen ((extChartAt I p.1).target ∩ (extChartAt I p.1).symm ⁻¹' V p) :=
      (continuousOn_extChartAt_symm p.1).isOpen_inter_preimage
        (isOpen_extChartAt_target p.1) (hV p)
    apply Metric.nhds_basis_closedBall.mem_iff.mp
    apply hopen.mem_nhds
    refine ⟨mem_extChartAt_target p.1, ?_⟩
    change (extChartAt I p.1).symm (extChartAt I p.1 p.1) ∈ V p
    rw [(extChartAt I p.1).left_inv (mem_extChartAt_source p.1)]
    exact hpV p
  choose r hr hsub using hlocal
  let W : C → Set M := fun p => (extChartAt I p.1).source ∩
    (extChartAt I p.1) ⁻¹' Metric.ball (extChartAt I p.1 p.1) (r p)
  have hW (p : C) : IsOpen (W p) :=
    (continuousOn_extChartAt p.1).isOpen_inter_preimage
      (isOpen_extChartAt_source p.1) Metric.isOpen_ball
  have hcover : C ⊆ ⋃ p, W p := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, mem_extChartAt_source q, Metric.mem_ball_self (hr ⟨q, hq⟩)⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover W hW hcover
  refine ⟨t, fun p => Metric.closedBall (extChartAt I p.1 p.1) (r p), ?_, ?_⟩
  · intro p
    exact ⟨isCompact_closedBall _ _, fun x hx => (hsub p hx).1,
      fun x hx => (hsub p hx).2⟩
  · intro q hq
    obtain ⟨p, hp, hqw⟩ := mem_iUnion₂.mp (ht hq)
    exact ⟨p, hp, hqw.1, Metric.ball_subset_interior_closedBall hqw.2⟩

/-- The same finite cores, chosen before the derivative order, control every
finite coordinate derivative of a smooth function near a compact subset. -/
theorem exists_compact_chart_cores_derivative_bounds
    {C U : Set M} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    {f : M → F} (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f U) :
    ∃ t : Finset C, ∃ K : C → Set E,
      (∀ p, IsCompact (K p) ∧ K p ⊆ (extChartAt I p.1).target ∧
        MapsTo (extChartAt I p.1).symm (K p) U) ∧
      (∀ q ∈ C, ∃ p ∈ t, q ∈ (extChartAt I p.1).source ∧
        extChartAt I p.1 q ∈ interior (K p)) ∧
      ∀ m : ℕ, ∃ B > 0, ∀ p ∈ t, ∀ x ∈ K p, ∀ k ≤ m,
        ‖iteratedFDeriv ℝ k (f ∘ (extChartAt I p.1).symm) x‖ ≤ B := by
  classical
  obtain ⟨t, K, hK, hc⟩ := exists_subordinate_compact_chart_cores (I := I) hC
    (fun _ => U) (fun _ => hU) (fun p => hCU p.2)
  refine ⟨t, K, hK, hc, ?_⟩
  intro m
  have hb (p : C) : ∃ B > 0, ∀ x ∈ K p, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (f ∘ (extChartAt I p.1).symm) x‖ ≤ B :=
    exists_compact_coordinate_derivative_bound hU hf p.1
      (hK p).1 (hK p).2.1 (hK p).2.2 m
  choose B hB hbound using hb
  let A := 1 + ∑ p ∈ t, B p
  have hn : 0 ≤ ∑ p ∈ t, B p := Finset.sum_nonneg (fun p _ => (hB p).le)
  refine ⟨A, by dsimp only [A]; linarith, ?_⟩
  intro p hp x hx k hk
  have hs := Finset.single_le_sum (fun q _ => (hB q).le) hp
  exact (hbound p x hx k hk).trans (by dsimp only [A]; linarith)

end ChartedSpace
