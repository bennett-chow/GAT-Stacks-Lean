/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Nested genuine chart domains through fixed linear coordinates -/
public section
noncomputable section
open Set TopologicalSpace
open scoped Manifold Topology
namespace Smoothability
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- At one actual interior point, nested coordinate opens have a compact
original inverse image in the genuine chart and prescribed open neighborhood. -/
theorem exists_nested_linear_chart_domains (a : M) (ha : I.IsInteriorPoint a)
    (U : Opens M) (haU : a ∈ U) (L : F ≃L[ℝ] E) :
    ∃ Ω V : Opens E, L (extChartAt I a a) ∈ V ∧
      IsCompact (closure (Ω : Set E)) ∧ IsCompact (closure (V : Set E)) ∧
      closure (V : Set E) ⊆ Ω ∧
      let K := ((extChartAt I a).symm ∘ L.symm) '' closure (Ω : Set E)
      IsCompact K ∧ K ⊆ (extChartAt I a).source ∧ K ⊆ U ∧
      (∀ x ∈ K, I.IsInteriorPoint x) ∧
      L '' ((extChartAt I a) '' K) = closure (Ω : Set E) := by
  let χ := extChartAt I a
  let D := interior χ.target ∩ χ.symm ⁻¹' (U : Set M)
  have hD : IsOpen D := ((continuousOn_extChartAt_symm (I := I) a).mono
    interior_subset).isOpen_inter_preimage isOpen_interior U.isOpen
  have haD : χ a ∈ D := by
    refine ⟨I.isInteriorPoint_iff.mp ha, ?_⟩
    change χ.symm (χ a) ∈ U
    rw [χ.left_inv (mem_extChartAt_source a)]
    exact haU
  let W := L '' D
  have hW : IsOpen W := L.toHomeomorph.isOpenMap _ hD
  have haW : L (χ a) ∈ W := mem_image_of_mem L haD
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds haW)
  let Ω : Opens E := ⟨Metric.ball (L (χ a)) r, Metric.isOpen_ball⟩
  let V : Opens E := ⟨Metric.ball (L (χ a)) (r / 2), Metric.isOpen_ball⟩
  have hΩc : IsCompact (closure (Ω : Set E)) :=
    (isCompact_closedBall (L (χ a)) r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hVc : IsCompact (closure (V : Set E)) :=
    (isCompact_closedBall (L (χ a)) (r / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hVO : closure (V : Set E) ⊆ Ω :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  have hΩW : closure (Ω : Set E) ⊆ W := Metric.closure_ball_subset_closedBall.trans hball
  have hin (y : E) (hy : y ∈ closure (Ω : Set E)) : L.symm y ∈ D := by
    rcases hΩW hy with ⟨z, hz, rfl⟩
    simpa only [L.symm_apply_apply] using hz
  let K := (χ.symm ∘ L.symm) '' closure (Ω : Set E)
  have hK : IsCompact K := hΩc.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) a).comp L.symm.continuous.continuousOn
      (fun y hy => interior_subset (hin y hy).1))
  have hKs : K ⊆ χ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact χ.map_target (interior_subset (hin y hy).1)
  refine ⟨Ω, V, Metric.mem_ball_self (by linarith), hΩc, hVc, hVO, hK, hKs, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hin y hy).2
  · rintro _ ⟨y, hy, rfl⟩
    have hsource : χ.symm (L.symm y) ∈ (chartAt H a).source := by
      have h := χ.map_target (interior_subset (hin y hy).1)
      simpa only [χ, extChartAt_source] using h
    apply (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
      (chart_mem_atlas H a) hsource).mpr
    change χ (χ.symm (L.symm y)) ∈ interior χ.target
    rw [χ.right_inv (interior_subset (hin y hy).1)]
    exact (hin y hy).1
  · apply subset_antisymm
    · rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      change L (χ (χ.symm (L.symm y))) ∈ closure (Ω : Set E)
      rw [χ.right_inv (interior_subset (hin y hy).1), L.apply_symm_apply]
      exact hy
    · intro y hy
      refine ⟨χ (χ.symm (L.symm y)), ⟨χ.symm (L.symm y), ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      rw [χ.right_inv (interior_subset (hin y hy).1), L.apply_symm_apply]

end Smoothability
