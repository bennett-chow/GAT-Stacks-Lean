/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularBoundary
import DifferentialGeometry.Topology.Manifold.LocalExtrema
import Mathlib.Topology.Algebra.Support
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Regular superlevels of the actual scalar function

These public local-defining-function statements expose the regular-superlevel
geometry needed by isoperimetry, without choosing an orientation or a boundary
atlas. The closure argument uses the pinned local-extremum differential theorem.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- At a regular value, closure of the strict superlevel is the weak superlevel.
The local-maximum argument also covers an empty level. -/
theorem closure_strict_superlevel_eq {f : M → ℝ} (hf : Continuous f) {r : ℝ}
    (hreg : ∀ x, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    closure {x | r < f x} = {x | r ≤ f x} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x (hx : r < f x) => hx.le)
      (isClosed_le continuous_const hf)
  · intro x hx
    by_contra hnot
    have hle : f x ≤ r := le_of_not_gt (fun h => hnot (subset_closure h))
    have heq : f x = r := hle.antisymm hx
    have hmax : IsLocalMax f x := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
      rw [heq]
      exact le_of_not_gt (fun h => hy (subset_closure h))
    apply hreg x heq
    ext v
    exact congrArg (fun A : E →L[ℝ] ℝ => A v)
      (hmax.mvfderiv_eq_zero (I := I) BoundarylessManifold.isInteriorPoint)

/-- The frontier is exactly the original regular level set. -/
theorem frontier_strict_superlevel_eq {f : M → ℝ} (hf : Continuous f) {r : ℝ}
    (hreg : ∀ x, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    frontier {x | r < f x} = {x | f x = r} := by
  rw [frontier, closure_strict_superlevel_eq hf hreg,
    (isOpen_lt continuous_const hf).interior_eq]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => h.2.antisymm h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- A regular superlevel of a smooth scalar function has smooth regular boundary,
with defining function r-f on the same manifold. -/
theorem hasRegularBoundary_strict_superlevel
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {r : ℝ}
    (hreg : ∀ x, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    HasRegularBoundary I ∞ {x | r < f x} := by
  intro x hx
  have hfx : f x = r := by
    rwa [frontier_strict_superlevel_eq hf.continuous hreg] at hx
  refine ⟨univ, (fun _ : M => r) - f, isOpen_univ, mem_univ x,
    (contMDiff_const.sub hf).contMDiffOn, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, hfx, sub_self]
  · change mvfderiv I ((fun _ : M => r) - f) x ≠ 0
    rw [mvfderiv_sub mdifferentiableAt_const (hf.mdifferentiableAt (by simp)),
      mvfderiv_const, zero_sub]
    exact neg_ne_zero.mpr (hreg x hfx)
  · intro y _
    change r < f y ↔ r - f y < 0
    exact sub_neg.symm

omit [I.Boundaryless] in
/-- A positive superlevel of a compactly supported function has compact closure
inside its original support. No ambient compactness or completeness is needed. -/
theorem isCompact_closure_strict_superlevel {f : M → ℝ}
    (hc : HasCompactSupport f) {r : ℝ} (hr : 0 < r) :
    IsCompact (closure {x | r < f x}) ∧ closure {x | r < f x} ⊆ tsupport f := by
  have hs : closure {x | r < f x} ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    exact subset_tsupport f (ne_of_gt (hr.trans hx))
  exact ⟨hc.of_isClosed_subset isClosed_closure hs, hs⟩

end RicciFlow.Geometry.Manifold
