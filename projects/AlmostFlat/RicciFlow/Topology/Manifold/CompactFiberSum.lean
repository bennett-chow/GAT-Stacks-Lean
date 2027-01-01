/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.CompactInverseBranches
import RicciFlow.Topology.IsLocalHomeomorph.CompactFiberSum
import Mathlib.Topology.Algebra.Support
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # Smooth sums of compactly supported weights over local-diffeomorphism fibers

The actual fiber sum is locally a finite sum over the inverse branches produced
from compactness. Terms can appear or disappear through zero without changing
the construction or its smoothness. Nonvanishing permits smooth normalization.
-/

noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace H X] [ChartedSpace H' Y] [T2Space X] [T2Space Y]
  {f : X → Y} {k : ℕ∞ω}

/-- Summing a smooth compactly supported vector-valued weight over the actual
fibers of a local diffeomorphism gives a smooth function on the target. -/
theorem IsLocalDiffeomorph.contMDiff_fiberSum
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (hf : IsLocalDiffeomorph I J k f) {w : X → A}
    (hw : ContMDiff I 𝓘(ℝ, A) k w) (hs : HasCompactSupport w) :
    ContMDiff J 𝓘(ℝ, A) k (fiberSum f w) := by
  intro y
  obtain ⟨s, V, e, hV, hy, he, hd, hc⟩ :=
    hf.exists_finite_inverseBranches_near_compact hs.isCompact y
  have hfinite : ContMDiffAt J 𝓘(ℝ, A) k (fun z => ∑ x ∈ s, w ((e x).symm z)) y :=
    ContMDiffAt.sum fun x hx => hw.contMDiffAt.comp y
      ((he x hx).2.2.contMDiffAt (hV.mem_nhds hy))
  apply hfinite.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hy] with z hz
  exact IsLocalHomeomorph.fiberSum_eq_sum_inverseBranches s e
    (fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩) hd
    (fun x hx hfx => hc x (subset_tsupport w hx) hfx) hz

/-- Every inverse-branch weight normalized by the actual fiber sum is smooth
on the part of its domain where the sum is nonzero. -/
theorem IsLocalDiffeomorph.contMDiffOn_normalized_inverseBranch_weight
    (hf : IsLocalDiffeomorph I J k f) {w : X → ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) k w) (hs : HasCompactSupport w)
    (e : OpenPartialHomeomorph X Y) (he : f = e) :
    ContMDiffOn J 𝓘(ℝ, ℝ) k
      (fun y => w (e.symm y) / fiberSum f w y)
      (e.target ∩ {y | fiberSum f w y ≠ 0}) := by
  apply ContMDiffOn.div₀
  · intro y hy
    exact hw.contMDiffAt.comp_contMDiffWithinAt y
      (((e.contMDiffOn_symm_of_isLocalDiffeomorph hf he).mono inter_subset_left) y hy)
  · exact (hf.contMDiff_fiberSum hw hs).contMDiffOn
  · exact fun _ hy => hy.2
