/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularBoundary
import RicciFlow.Topology.Manifold.PartialChartFrontier
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Actual C1 regular domains under a partial smooth coordinate change -/
set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Manifold
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A C1 regular domain remains C1 regular under an actual smooth partial
chart containing its compact closure. The defining functions are composed
with the inverse chart; nonzero differentials follow from its invertibility. -/
theorem HasRegularBoundary.image_partialDiffeomorph
    {S : Set M} (hregular : HasRegularBoundary I 1 S)
    (Φ : PartialDiffeomorph I J M N ∞)
    (hK : IsCompact (closure S)) (hS : closure S ⊆ Φ.source) :
    HasRegularBoundary J 1 (Φ '' S) := by
  intro y hy
  have he := RicciFlow.Topology.image_frontier_of_compact_closure
    Φ.toOpenPartialHomeomorph hK hS
  change Φ '' frontier S = frontier (Φ '' S) at he
  rw [← he] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hxS := hS (frontier_subset_closure hx)
  have hyt := Φ.map_source hxS
  have hback : Φ.symm.toPartialEquiv (Φ.toPartialEquiv x) = x := Φ.left_inv hxS
  obtain ⟨U, f, hU, hxU, hf, hfx, hdf, hside⟩ := hregular x hx
  let V := Φ.target ∩ Φ.symm ⁻¹' U
  have hV : IsOpen V :=
    Φ.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_target hU
  have hyV : Φ x ∈ V := ⟨hyt, by simpa only [mem_preimage, hback] using hxU⟩
  refine ⟨V, f ∘ Φ.symm, hV, hyV, ?_, ?_, ?_, ?_⟩
  · exact hf.comp ((Φ.symm.contMDiffOn_toFun.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))).mono
      (inter_subset_left)) (fun _ hy => hy.2)
  · simpa only [Function.comp_apply, hback] using hfx
  · have hF := (hf.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt
      (by decide : (1 : WithTop ℕ∞) ≠ 0)
    have hG := Φ.symm.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0) hyt
    have hc := mfderiv_comp (Φ x) (hback.symm ▸ hF) hG
    have hsurj := ((Φ.symm.isLocalDiffeomorphAt J I ∞ hyt).mfderivToContinuousLinearEquiv
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)).surjective
    intro hz
    have hn : mfderiv I 𝓘(ℝ, ℝ) f (Φ.symm.toPartialEquiv (Φ.toPartialEquiv x)) ≠ 0 := by
      exact (congrArg (fun z : M => mfderiv I 𝓘(ℝ, ℝ) f z ≠ 0) hback).mpr hdf
    apply hn
    ext v
    obtain ⟨w, hw⟩ := hsurj v
    have he := DFunLike.congr_fun hz w
    rw [hc] at he
    change mfderiv I 𝓘(ℝ, ℝ) f (Φ.symm.toPartialEquiv (Φ.toPartialEquiv x))
      (mfderiv J I Φ.symm (Φ x) w) = 0 at he
    change mfderiv J I Φ.symm (Φ x) w = v at hw
    change mfderiv I 𝓘(ℝ, ℝ) f (Φ.symm.toPartialEquiv (Φ.toPartialEquiv x)) v = 0
    simpa only [hw] using he
  · intro z hz
    change z ∈ Φ '' S ↔ f (Φ.symm z) < 0
    rw [← hside _ hz.2]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hb : Φ.symm.toPartialEquiv (Φ.toPartialEquiv w) = w :=
        Φ.left_inv (hS (subset_closure hw))
      simpa only [hb] using hw
    · intro hw
      exact ⟨Φ.symm z, hw, Φ.right_inv hz.1⟩

end RicciFlow.Geometry.Manifold
