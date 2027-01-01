/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularSuperlevel
import RicciFlow.Topology.Connected.CompactComponents
import DifferentialGeometry.Topology.Manifold.RegularLevel.Components

/-! # The actual connected components of a regular superlevel -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Manifold.RegularLevel
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem frontier_component_subset [LocallyConnectedSpace M]
    {U : Set M} (hU : IsOpen U) (p : M) :
    frontier (connectedComponentIn U p) ⊆ frontier U := by
  rw [hU.frontier_eq, hU.connectedComponentIn.frontier_eq]
  rintro x ⟨hx, hxnot⟩
  exact ⟨closure_mono (connectedComponentIn_subset U p) hx,
    fun hxU => hxnot ((closure_connectedComponentIn_inter U p).subset ⟨hx, hxU⟩)⟩

/-- Positive regular superlevels of a compactly supported smooth function have
finitely many nonempty components, without ambient compactness. -/
theorem finite_components_strict_superlevel {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ x, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    (connectedComponentIn {x | r < f x} '' {x | r < f x}).Finite := by
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  apply RicciFlow.Topology.finite_connectedComponentIn_image
    (isCompact_closure_strict_superlevel hc hr).1
  intro x hx
  by_cases hxr : r < f x
  · let U := {y | r < f y}
    have hU : IsOpen U := isOpen_lt continuous_const hf.continuous
    refine ⟨connectedComponentIn U x, hU.connectedComponentIn,
      mem_connectedComponentIn hxr, ?_⟩
    rw [inter_eq_left.mpr (connectedComponentIn_subset U x)]
    exact isPreconnected_connectedComponentIn
  · have hfx : f x = r := by
      rw [closure_strict_superlevel_eq hf.continuous hreg] at hx
      exact (le_of_not_gt hxr).antisymm hx
    exact exists_open_isPreconnected_superlevel_inter
      I hf hfx (hreg x hfx)

/-- Each actual component inherits smooth regular boundary from the same
defining function. The source C1 test class therefore applies to it. -/
theorem hasRegularBoundary_component_strict_superlevel {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {r : ℝ}
    (hreg : ∀ x, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (p : M) :
    HasRegularBoundary I ∞ (connectedComponentIn {x | r < f x} p) := by
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  intro x hx
  have hfx : f x = r := by
    have hxU := frontier_component_subset (isOpen_lt continuous_const hf.continuous) p hx
    rwa [frontier_strict_superlevel_eq hf.continuous hreg] at hxU
  obtain ⟨V, hV, hxV, hVc⟩ :=
    exists_open_isPreconnected_superlevel_inter
      I hf hfx (hreg x hfx)
  have hsub := RicciFlow.Topology.inter_subset_connectedComponentIn_of_mem_closure
    (hV.mem_nhds hxV) hVc (frontier_subset_closure hx)
  refine ⟨V, (fun _ : M => r) - f, hV, hxV,
    (contMDiff_const.sub hf).contMDiffOn, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, hfx, sub_self]
  · change mvfderiv I ((fun _ : M => r) - f) x ≠ 0
    rw [mvfderiv_sub mdifferentiableAt_const (hf.mdifferentiableAt (by simp)),
      mvfderiv_const, zero_sub]
    exact neg_ne_zero.mpr (hreg x hfx)
  · intro y hy
    change y ∈ connectedComponentIn {x | r < f x} p ↔ r - f y < 0
    constructor
    · intro hyC
      exact sub_neg.mpr (connectedComponentIn_subset {x | r < f x} p hyC)
    · intro hyf
      exact hsub ⟨hy, sub_neg.mp hyf⟩

/-- Distinct components of a regular superlevel have disjoint closures. There
are no shared boundary sheets when component areas are summed. -/
theorem disjoint_closure_components_strict_superlevel {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {r : ℝ}
    (hreg : ∀ x, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) {p q : M}
    (hne : connectedComponentIn {x | r < f x} p ≠
      connectedComponentIn {x | r < f x} q) :
    Disjoint (closure (connectedComponentIn {x | r < f x} p))
      (closure (connectedComponentIn {x | r < f x} q)) := by
  apply Set.disjoint_left.mpr
  intro x hp hq
  apply hne
  by_cases hx : r < f x
  · have hxp := (closure_connectedComponentIn_inter {x | r < f x} p).subset ⟨hp, hx⟩
    have hxq := (closure_connectedComponentIn_inter {x | r < f x} q).subset ⟨hq, hx⟩
    exact (connectedComponentIn_eq hxp).trans (connectedComponentIn_eq hxq).symm
  · have hfx : f x = r := by
      have hle := closure_mono (connectedComponentIn_subset {x | r < f x} p) hp
      rw [closure_strict_superlevel_eq hf.continuous hreg] at hle
      exact (le_of_not_gt hx).antisymm hle
    exact superlevel_connectedComponentIn_eq_of_mem_closure
      I hf hfx (hreg x hfx) hp hq

end RicciFlow.Geometry.Manifold
