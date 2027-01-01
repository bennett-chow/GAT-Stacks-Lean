/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.Puncturing
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Simply connected complements of closed discrete Euclidean subsets -/

public section
noncomputable section

open Set Metric Topology

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

omit [NormedSpace ℝ E] in
/-- A closed discrete subset has finitely many points in each closed metric ball. -/
theorem finite_closedDiscrete_inter_closedBall {s : Set E}
    (hs : IsClosed s) (hd : IsDiscrete s) (p : E) (r : ℝ) :
    (s ∩ closedBall p r).Finite :=
  ((isCompact_closedBall p r).inter_left hs).finite (hd.mono inter_subset_left)

/-- In real dimension at least three, every loop in the complement of a closed
discrete set contracts there. Compactness puts the loop in a ball, where only
finitely many deleted points occur, reducing the proof to finite puncturing. -/
theorem isSimplyConnected_compl_closedDiscrete (hE : 2 < Module.rank ℝ E)
    {s : Set E} (hs : IsClosed s) (hd : IsDiscrete s) : IsSimplyConnected sᶜ := by
  have hc : IsPathConnected sᶜ := hs.isOpen_compl.isConnected_iff_isPathConnected.mp
    (TauCeti.isConnected_compl_of_isDiscrete_of_one_lt_rank
      (Cardinal.one_lt_two.trans hE) hs hd)
  let : PathConnectedSpace ↥(sᶜ) := isPathConnected_iff_pathConnectedSpace.mp hc
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x γ => ?_⟩
  have hcompact : IsCompact (range (fun t => (γ t : E))) :=
    isCompact_range (continuous_subtype_val.comp γ.continuous)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).mp hcompact.isBounded
  have hrpos : 0 < r := (norm_nonneg (x : E)).trans_lt (by
    simpa only [mem_ball, dist_zero_right, γ.source] using hr (mem_range_self 0))
  let B : TopologicalSpace.Opens E := ⟨ball 0 r, isOpen_ball⟩
  let F : Set B := Subtype.val ⁻¹' s
  have hF : F.Finite := by
    have hf := finite_closedDiscrete_inter_closedBall hs hd (0 : E) r
    apply (hf.preimage (f := (Subtype.val : B → E)) Subtype.val_injective.injOn).subset
    intro y hy
    exact ⟨hy, mem_closedBall.mpr (le_of_lt y.property)⟩
  let : ContractibleSpace B := (convex_ball (0 : E) r).contractibleSpace
    ⟨0, mem_ball_self hrpos⟩
  let : SimplyConnectedSpace ↥(Fᶜ) := isSimplyConnected_compl_finite hE hF
  have hxr : x.1 ∈ ball (0 : E) r := by
    simpa only [γ.source] using hr (mem_range_self 0)
  let y : ↥(Fᶜ) := ⟨⟨x.1, hxr⟩, x.property⟩
  let δ : Path y y :=
    { toFun t := ⟨⟨(γ t).1, hr (mem_range_self t)⟩, (γ t).property⟩
      continuous_toFun := by fun_prop
      source' := by
        apply Subtype.ext
        apply Subtype.ext
        change (γ 0).1 = x.1
        exact congrArg Subtype.val γ.source
      target' := by
        apply Subtype.ext
        apply Subtype.ext
        change (γ 1).1 = x.1
        exact congrArg Subtype.val γ.target }
  let j : C(↥(Fᶜ), ↥(sᶜ)) :=
    ⟨fun z => ⟨z.1.1, z.property⟩, by fun_prop⟩
  have hδ : δ.map j.continuous = γ := by ext t; rfl
  have hnull := (SimplyConnectedSpace.paths_homotopic δ (Path.refl y)).map j
  simpa only [hδ, Path.map_refl, j, ContinuousMap.coe_mk, y] using hnull

end Smoothability
