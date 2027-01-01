/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Calculus across identity diffeomorphisms of manifold models

An identity diffeomorphism changes the model while retaining the same points,
topology, functions and subsets. The time-product construction retains the
same time coordinate as well.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace RicciFlow.Geometry.Manifold
variable {E F G H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H}
  {I' : ModelWithCorners ℝ G H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Scalar or manifold-valued smoothness on the exact same subset is invariant
under an identity diffeomorphism between models. -/
theorem contMDiffOn_iff_of_identity_diffeomorph
    (Φ : M ≃ₘ⟮I, J⟯ M) (hΦ : ∀ x, Φ x = x) {n : ℕ∞ω} (hn : n ≤ ∞)
    {f : M → N} {U : Set M} : ContMDiffOn I I' n f U ↔ ContMDiffOn J I' n f U := by
  have hmap : (Φ : M → M) = id := funext hΦ
  have hinv : (Φ.symm : M → M) = id := by
    funext x
    have h := Φ.apply_symm_apply x
    simpa only [hΦ, id_eq] using h
  simpa only [hmap, hinv, Function.comp_id, preimage_id_eq, id_eq] using
    (Φ.contMDiffOn_comp_diffeomorph_iff (I' := I') hn (f := f) (s := U))

/-- Pointwise smoothness is invariant under an identity change of model. -/
theorem contMDiffAt_iff_of_identity_diffeomorph
    (Φ : M ≃ₘ⟮I, J⟯ M) (hΦ : ∀ x, Φ x = x) {n : ℕ∞ω} (hn : n ≤ ∞)
    {f : M → N} {x : M} : ContMDiffAt I I' n f x ↔ ContMDiffAt J I' n f x := by
  have hmap : (Φ : M → M) = id := funext hΦ
  simpa only [hmap, Function.comp_id, hΦ] using
    (Φ.contMDiffAt_comp_diffeomorph_iff (I' := I') hn (f := f) (x := x))

/-- Global smoothness is invariant under an identity change of model. -/
theorem contMDiff_iff_of_identity_diffeomorph
    (Φ : M ≃ₘ⟮I, J⟯ M) (hΦ : ∀ x, Φ x = x) {n : ℕ∞ω} (hn : n ≤ ∞)
    {f : M → N} : ContMDiff I I' n f ↔ ContMDiff J I' n f := by
  rw [← contMDiffOn_univ, ← contMDiffOn_univ]
  exact contMDiffOn_iff_of_identity_diffeomorph Φ hΦ hn

/-- Product with real time for a diffeomorphism between different model vector spaces. -/
def timeModelDiffeomorph (Φ : M ≃ₘ⟮I, J⟯ M) :
    (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × M) where
  toEquiv := (Equiv.refl ℝ).prodCongr Φ.toEquiv
  contMDiff_toFun := contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (Φ.symm.contMDiff.comp contMDiff_snd)

/-- The square of a diffeomorphism between different model vector spaces. -/
def squareModelDiffeomorph (Φ : M ≃ₘ⟮I, J⟯ M) :
    (M × M) ≃ₘ⟮I.prod I, J.prod J⟯ (M × M) where
  toEquiv := Φ.toEquiv.prodCongr Φ.toEquiv
  contMDiff_toFun := (Φ.contMDiff.comp contMDiff_fst).prodMk (Φ.contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    (Φ.symm.contMDiff.comp contMDiff_fst).prodMk (Φ.symm.contMDiff.comp contMDiff_snd)

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H']
    [TopologicalSpace N] [ChartedSpace H' N] in
/-- The product with unchanged real time remains an identity diffeomorphism. -/
theorem identity_diffeomorph_time_product
    (Φ : M ≃ₘ⟮I, J⟯ M) (hΦ : ∀ x, Φ x = x) (q : ℝ × M) :
    timeModelDiffeomorph Φ q = q :=
  Prod.ext rfl (hΦ q.2)

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H']
    [TopologicalSpace N] [ChartedSpace H' N] in
/-- The square of an identity model diffeomorphism also fixes every pair. -/
theorem identity_diffeomorph_square
    (Φ : M ≃ₘ⟮I, J⟯ M) (hΦ : ∀ x, Φ x = x) (q : M × M) :
    squareModelDiffeomorph Φ q = q :=
  Prod.ext (hΦ q.1) (hΦ q.2)

end RicciFlow.Geometry.Manifold
