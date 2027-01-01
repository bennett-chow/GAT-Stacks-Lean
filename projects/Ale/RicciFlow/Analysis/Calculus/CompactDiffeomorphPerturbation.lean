/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.LocalNearIdentity

/-! # Stability of a partial C1 diffeomorphism under a compact perturbation

The inverse derivative is bounded on the actual compact image of the support.
A sufficiently small derivative error can therefore be conjugated to a
perturbation of the identity. Extending it by the identity produces a global
C1 diffeomorphism on the target vector space, with an exact formula on the
original partial diffeomorphism's source.
-/

noncomputable section
open Set Filter Function Manifold
open scoped Topology ContDiff Manifold NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a fixed compact subset of the source of a partial C1 diffeomorphism,
small derivative perturbations are realized by a global target diffeomorphism
which fixes the complement of the actual compact image. -/
theorem PartialDiffeomorph.exists_compact_perturbation_tolerance
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ e.source) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : E → E,
      ContDiffOn ℝ 1 g e.source → EqOn g e (e.source \ K) →
      (∀ x ∈ K, ‖fderiv ℝ g x - fderiv ℝ e x‖ < ε) →
      ∃ d : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
        (∀ x ∈ e.source, d (e x) = g x) ∧ EqOn d id (e '' K)ᶜ := by
  have hf : ContDiffOn ℝ 1 e e.source := e.contMDiffOn.contDiffOn
  have hi : ContDiffOn ℝ 1 e.toPartialEquiv.symm e.target := e.symm.contMDiffOn.contDiffOn
  have hC : IsCompact (e '' K) := hK.image_of_continuousOn (hf.continuousOn.mono hKU)
  have hCV : e '' K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.toPartialEquiv.map_source (hKU hx)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn
    ((hi.continuousOn_fderiv_of_isOpen e.open_target le_rfl).mono hCV)
  let A := max B 0 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let ε := 1 / (2 * A)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεA : ε * A = 1 / 2 := by dsimp [ε]; field_simp
  refine ⟨ε, hε, ?_⟩
  intro g hg hfix hnear
  have hcomp : ContDiffOn ℝ 1 (g ∘ e.toPartialEquiv.symm) e.target :=
    hg.comp hi (fun _ hy => e.toPartialEquiv.map_target hy)
  have hfixed : EqOn (g ∘ e.toPartialEquiv.symm) id (e.target \ e '' K) := by
    intro y hy
    have hx : e.toPartialEquiv.symm y ∈ e.source := e.toPartialEquiv.map_target hy.1
    have hxK : e.toPartialEquiv.symm y ∉ K := by
      intro hxK
      exact hy.2 ⟨e.toPartialEquiv.symm y, hxK, e.toPartialEquiv.right_inv hy.1⟩
    exact (hfix ⟨hx, hxK⟩).trans (e.toPartialEquiv.right_inv hy.1)
  have hbound (y : E) (hy : y ∈ e '' K) :
      ‖fderiv ℝ (g ∘ e.toPartialEquiv.symm) y - ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ≥0) := by
    have hyV := hCV hy
    have hxU := e.toPartialEquiv.map_target hyV
    have hxK : e.toPartialEquiv.symm y ∈ K := by
      obtain ⟨x, hx, rfl⟩ := hy
      simpa only [e.toPartialEquiv.left_inv (hKU hx)] using hx
    have hdi := (hi.contDiffAt (e.open_target.mem_nhds hyV)).differentiableAt (by simp)
    have hdf := (hf.contDiffAt (e.open_source.mem_nhds hxU)).differentiableAt (by simp)
    have hdg := (hg.contDiffAt (e.open_source.mem_nhds hxU)).differentiableAt (by simp)
    have hinv : e ∘ e.toPartialEquiv.symm =ᶠ[𝓝 y] id := by
      filter_upwards [e.open_target.mem_nhds hyV] with z hz
      exact e.toPartialEquiv.right_inv hz
    have hchain : (fderiv ℝ e (e.toPartialEquiv.symm y)).comp (fderiv ℝ e.toPartialEquiv.symm y) =
        ContinuousLinearMap.id ℝ E := by
      rw [← fderiv_comp y hdf hdi, hinv.fderiv_eq, fderiv_id]
    rw [fderiv_comp y hdg hdi, ← hchain, ← ContinuousLinearMap.sub_comp]
    have hn := ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ g (e.toPartialEquiv.symm y) - fderiv ℝ e (e.toPartialEquiv.symm y))
      (fderiv ℝ e.toPartialEquiv.symm y)
    have hb : ‖fderiv ℝ e.toPartialEquiv.symm y‖ ≤ A :=
      (hB y hy).trans (by dsimp [A]; linarith [le_max_left B 0])
    have hm := mul_le_mul (hnear _ hxK).le hb (norm_nonneg _) hε.le
    have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hc]
    exact hn.trans (hm.trans_eq hεA)
  obtain ⟨d, hd, hdfix⟩ := hcomp.exists_C1_diffeomorph_extension_of_fderiv_near_id
    e.open_target hC.isClosed hCV hfixed (by norm_num : (1 / 2 : ℝ≥0) < 1) hbound
  refine ⟨d, ?_, hdfix⟩
  intro x hx
  simpa only [Function.comp_apply, e.toPartialEquiv.left_inv hx] using
    hd (e.toPartialEquiv.map_source hx)
