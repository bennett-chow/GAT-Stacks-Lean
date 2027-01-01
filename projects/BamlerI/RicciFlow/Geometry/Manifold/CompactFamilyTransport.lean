/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CompactTestTransport

/-! # Transport of one compactly supported family through a fixed core -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N]

/-- A fixed partial diffeomorphism transports a smooth time-dependent family
with one compact spatial support. Smoothness is within the original time set,
so this also preserves genuine closed-time endpoint regularity. -/
theorem compact_family_transport
    (e : PartialDiffeomorph I J M N ∞) {S : Set ℝ} {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (S ×ˢ univ))
    {Q : Set M} (hQ : IsCompact Q) (hQs : Q ⊆ e.source)
    (hz : ∀ t ∈ S, ∀ x ∉ Q, u t x = 0) :
    let v := fun t => e.target.indicator (fun y => u t (e.symm y))
    IsCompact (e '' Q) ∧ e '' Q ⊆ e.target ∧
      (∀ t ∈ S, tsupport (v t) ⊆ e '' Q) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => v p.1 p.2) (S ×ˢ univ) ∧
      (∀ t, ∀ x ∈ e.source, v t (e x) = u t x) ∧
      (∀ t, ∀ y ∉ e.target, v t y = 0) := by
  classical
  let v := fun t => e.target.indicator (fun y => u t (e.symm y))
  have hL : IsCompact (e '' Q) :=
    hQ.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hQs)
  have hLt : e '' Q ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hQs hx)
  have hs : ∀ t ∈ S, tsupport (v t) ⊆ e '' Q := by
    intro t ht
    apply closure_minimal _ hL.isClosed
    intro y hy
    have hyt : y ∈ e.target := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    have hqy : e.symm y ∈ Q := by
      by_contra h
      exact hy (by simp only [v, indicator_of_mem hyt, hz t ht _ h])
    exact ⟨e.symm y, hqy, e.right_inv hyt⟩
  refine ⟨hL, hLt, hs, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hpt : p.2 ∈ e.target
    · have he : ContMDiffAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod I) ∞
          (fun q : ℝ × N => (q.1, e.symm q.2)) p :=
        contMDiffAt_fst.prodMk ((e.contMDiffOn_invFun p.2 hpt).contMDiffAt
          (e.open_target.mem_nhds hpt) |>.comp p contMDiffAt_snd)
      have hd : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × N => u q.1 (e.symm q.2)) (S ×ˢ univ) p :=
        (hu (p.1, e.symm p.2) ⟨hp.1, mem_univ _⟩).comp p he.contMDiffWithinAt
          (show MapsTo (fun q : ℝ × N => (q.1, e.symm q.2))
            (S ×ˢ univ) (S ×ˢ univ) from fun q hq => ⟨hq.1, mem_univ _⟩)
      apply hd.congr_of_eventuallyEq (f₁ := fun q : ℝ × N => v q.1 q.2)
      · filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
          (e.open_target.mem_nhds hpt))] with q hq
        exact indicator_of_mem (show q.2 ∈ e.target from hq) (fun y : N => u q.1 (e.symm y))
      · exact indicator_of_mem hpt (fun y : N => u p.1 (e.symm y))
    · have hpL : p.2 ∉ e '' Q := fun h => hpt (hLt h)
      apply contMDiffWithinAt_const.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
          (hL.isClosed.isOpen_compl.mem_nhds hpL))] with q hq hqL
        exact image_eq_zero_of_notMem_tsupport (fun h => hqL (hs q.1 hq.1 h))
      · exact indicator_of_notMem hpt _
  · intro t x hx
    change e.target.indicator (fun y => u t (e.symm y)) (e x) = u t x
    rw [indicator_of_mem (e.map_source hx)]
    exact congrArg (u t) (e.left_inv hx)
  · intro t y hy
    exact indicator_of_notMem hy _

end RicciFlow.Geometry.Manifold
