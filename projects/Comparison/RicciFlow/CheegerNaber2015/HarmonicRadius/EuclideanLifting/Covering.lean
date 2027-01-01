/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.LeftInverse
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting

/-! # A single smooth inverse branch over a ball of regular values -/

noncomputable section
open Set Metric Manifold Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.HarmonicRadius

private theorem localHomeomorph_subtypeVal_interior {X : Type*} [TopologicalSpace X]
    (K : Set X) : IsLocalHomeomorphOn (Subtype.val : K → X) (Subtype.val ⁻¹' interior K) := by
  let V : Set K := Subtype.val ⁻¹' interior K
  have ho : IsOpen V := isOpen_interior.preimage continuous_subtype_val
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro x hx
  refine ⟨V, ho.mem_nhds hx, ⟨Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal,
    ?_⟩⟩
  convert isOpen_interior (s := K) using 1
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact z.property
  · intro hy
    exact ⟨⟨⟨y, interior_subset hy⟩, hy⟩, rfl⟩

theorem exists_partialDiffeomorph_of_interior_regular_values
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {u : M → E} {K : Set M} (hK : IsCompact K) (hu : ContinuousOn u K)
    {p : M} (hp : p ∈ K) (hzero : u p = 0) {R : ℝ} (hR : 0 < R)
    (hb : ∀ x ∈ K, u x ∈ ball 0 R → x ∈ interior K)
    (hreg : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ u (interior K)) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞,
      φ.source = ball 0 R ∧ φ 0 = p ∧ (φ.symm : M → E) = u ∧ φ.target ⊆ interior K := by
  classical
  let D := ball (0 : E) R
  let F : K → E := fun x => u x
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : LocallyPathConnectedSpace D := (convex_ball (0 : E) R).locallyPathConnectedSpace
  let _ : ContractibleSpace D := Metric.contractibleSpace_ball hR
  have hf : IsCoveringMapOn F D := IsCoveringMapOn.of_isLocalHomeomorphOn hu.domRestrict <|
    hreg.isLocalHomeomorphOn.comp
      ((localHomeomorph_subtypeVal_interior K).mono (fun x hx => hb x x.property hx))
      (fun x hx => hb x x.property hx)
  let z : D := ⟨0, mem_ball_self hR⟩
  let incl : C(D, E) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨l, ⟨hl0, hl⟩, _⟩ := hf.existsUnique_continuousMap_lifts incl
    (a₀ := z) (e₀ := ⟨p, hp⟩) hzero Subtype.property
  let s : E → M := fun x => if hx : x ∈ D then (l ⟨x, hx⟩ : M) else p
  have hs (x : D) : s x = (l x : M) := dite_eq_left x.property
  have hcont : ContinuousOn s D := continuousOn_iff_continuous_domRestrict.mpr <|
    (continuous_subtype_val.comp l.continuous).congr (fun x => (hs x).symm)
  have hleft : LeftInvOn u s D := by
    intro x hx
    rw [show s x = (l ⟨x, hx⟩ : M) from hs ⟨x, hx⟩]
    exact congrFun hl ⟨x, hx⟩
  have him (x : E) (hx : x ∈ D) : s x ∈ interior K := by
    apply hb _ _ ((hleft hx).symm ▸ hx)
    rw [show s x = (l ⟨x, hx⟩ : M) from hs ⟨x, hx⟩]
    exact (l ⟨x, hx⟩).property
  have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s D := by
    intro x hx
    obtain ⟨ψ, hxψ, hψ⟩ := hreg ⟨s x, him x hx⟩
    have hxψ' : x ∈ ψ.target := by
      rw [← hleft hx, hψ hxψ]
      exact ψ.map_source hxψ
    apply ContMDiffAt.contMDiffWithinAt
    apply (ψ.contMDiffOn_invFun.contMDiffAt (ψ.open_target.mem_nhds hxψ')).congr_of_eventuallyEq
    filter_upwards [(hcont.continuousAt (isOpen_ball.mem_nhds hx)).preimage_mem_nhds
      (ψ.open_source.mem_nhds hxψ), isOpen_ball.mem_nhds hx] with y hy hyD
    change s y = ψ.symm y
    exact ((ψ.left_inv hy).symm.trans (congrArg ψ.symm ((hψ hy).symm.trans (hleft hyD))))
  obtain ⟨φ, hsrc, htgt, hφ, hinv⟩ := hleft.exists_partialDiffeomorph isOpen_ball hsm
    (fun x hx => (hreg ⟨s x, him x hx⟩).contMDiffAt) rfl
  refine ⟨φ, hsrc, ?_, hinv, ?_⟩
  · rw [hφ, hs z]
    exact congrArg Subtype.val hl0
  · rw [htgt]
    exact image_subset_iff.mpr him

end DifferentialGeometry.HarmonicRadius
