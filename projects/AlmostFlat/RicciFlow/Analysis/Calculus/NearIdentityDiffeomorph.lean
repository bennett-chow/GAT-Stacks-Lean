/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # A global C1 diffeomorphism from a small derivative perturbation

A uniform derivative error smaller than one gives global injectivity and
surjectivity by the existing quantitative inverse theorem. The local inverse
theorem supplies C1 regularity of the actual inverse. No compact support,
finite dimension, or assumed global inverse is required.
-/

noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A C1 self-map of a real Banach space whose derivative is uniformly within
less than one of the identity is the underlying map of a global C1 diffeomorphism. -/
theorem ContDiff.exists_C1_diffeomorph_of_fderiv_near_id
    {f : E → E} (hf : ContDiff ℝ 1 f) {c : ℝ≥0} (hc : c < 1)
    (hbound : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ c) :
    ∃ d : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (d : E → E) = f := by
  have hdiff := hf.differentiable (by simp)
  have happ : ApproximatesLinearOn f
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ c := by
    intro x _ y _
    have hderiv : ∀ z ∈ (univ : Set E),
        ‖fderiv ℝ (fun w => f w - w) z‖ ≤ c := by
      intro z _
      change ‖fderiv ℝ (f - id) z‖ ≤ c
      rw [fderiv_sub (hdiff z) differentiableAt_id, fderiv_id]
      exact hbound z
    have hh := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hdiff z).sub differentiableAt_id) hderiv (mem_univ y) (mem_univ x)
    convert hh using 1
    congr 1
    change f x - f y - (x - y) = (f x - x) - (f y - y)
    abel
  have hsmall : Subsingleton E ∨
      c < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · let := hE
      exact Or.inr (by simpa using hc)
  have hbij : Bijective f := ⟨Set.injOn_univ.mp (happ.injOn hsmall), happ.surjective hsmall⟩
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f := by
    intro x
    apply DifferentialGeometry.Coordinates.contMDiffAt_isLocalDiffeomorphAt
      le_rfl (by simp) hf.contMDiff.contMDiffAt
    simp only [mfld_simps]
    apply DifferentialGeometry.Coordinates.isInvertible_of_norm_id_sub_lt
    rw [norm_sub_rev]
    exact (hbound x).trans_lt (show (c : ℝ) < 1 from hc)
  exact ⟨hloc.diffeomorphOfBijective hbij, rfl⟩
