/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Covering.Quotient

/-! # Coverings from locally invertible free orbit quotients -/

open Set Topology
variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [Group G] [MulAction G E] [ContinuousConstSMul G E] [IsCancelSMul G E]

/-- A surjective local homeomorphism whose fibers are the orbits of a
continuous free action is a genuine quotient covering. Local injectivity
produces disjoint translates of an actual neighborhood. -/
theorem IsLocalHomeomorph.isQuotientCoveringMap_of_fibers {f : E → X}
    (hf : IsLocalHomeomorph f) (hsurj : Function.Surjective f)
    (hfG : ∀ {x y}, f x = f y ↔ x ∈ MulAction.orbit G y) :
    IsQuotientCoveringMap f G := by
  refine { hf.isOpenMap.isQuotientMap hf.continuous hsurj with
    continuous_const_smul := continuous_const_smul
    apply_eq_iff_mem_orbit := hfG
    disjoint := ?_ }
  intro x
  obtain ⟨e, hx, he⟩ := hf x
  refine ⟨e.source, e.open_source.mem_nhds hx, ?_⟩
  intro g hg
  obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := hg
  have hfy : f (g • y) = f y := hfG.mpr ⟨g, rfl⟩
  have heq : e (g • y) = e y := by simpa only [he] using hfy
  have hfix : g • y = y := e.injOn hz hy heq
  exact (isCancelSMul_iff_eq_one_of_smul_eq.mp inferInstance) g y hfix
