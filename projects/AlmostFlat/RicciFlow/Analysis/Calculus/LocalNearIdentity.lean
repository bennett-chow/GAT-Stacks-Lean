/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.NearIdentityDiffeomorph

/-! # Extending a local small perturbation by the identity

The map is only C1 on its open domain. Agreement with the identity off a
closed subset strictly inside that domain makes extension by the identity
C1 across the boundary. A derivative bound on the closed subset then gives
an actual global C1 diffeomorphism.
-/

noncomputable section
open Set Filter Function Manifold
open scoped Topology ContDiff Manifold NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A local C1 perturbation of the identity supported in a closed subset of
its open domain extends to a global C1 diffeomorphism if its derivative is
uniformly within less than one of the identity on that subset. -/
theorem ContDiffOn.exists_C1_diffeomorph_extension_of_fderiv_near_id
    {f : E → E} {U K : Set E} (hf : ContDiffOn ℝ 1 f U)
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hfix : EqOn f id (U \ K)) {c : ℝ≥0} (hc : c < 1)
    (hbound : ∀ x ∈ K, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ c) :
    ∃ d : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      EqOn d f U ∧ EqOn d id Kᶜ := by
  classical
  let q : E → E := fun x => if x ∈ U then f x else x
  have hlocal (x : E) (hx : x ∈ U) : q =ᶠ[𝓝 x] f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ite_eq_left hy
  have hfixed (x : E) (hx : x ∉ K) : q x = x := by
    by_cases hy : x ∈ U
    · exact (ite_eq_left hy).trans (hfix ⟨hy, hx⟩)
    · exact ite_eq_right hy
  have hout (x : E) (hx : x ∉ K) : q =ᶠ[𝓝 x] id := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact hfixed y hy
  have hq : ContDiff ℝ 1 q := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ K
    · exact (hf.contDiffAt (hU.mem_nhds (hKU hx))).congr_of_eventuallyEq
        (hlocal x (hKU hx))
    · exact contDiffAt_id.congr_of_eventuallyEq (hout x hx)
  have hb (x : E) : ‖fderiv ℝ q x - ContinuousLinearMap.id ℝ E‖ ≤ c := by
    by_cases hx : x ∈ K
    · rw [(hlocal x (hKU hx)).fderiv_eq]
      exact hbound x hx
    · rw [(hout x hx).fderiv_eq, fderiv_id, sub_self, norm_zero]
      exact c.coe_nonneg
  obtain ⟨d, hd⟩ := hq.exists_C1_diffeomorph_of_fderiv_near_id hc hb
  refine ⟨d, ?_, ?_⟩
  · intro x hx
    rw [hd]
    exact (hlocal x hx).eq_of_nhds
  · intro x hx
    rw [hd]
    exact hfixed x hx
