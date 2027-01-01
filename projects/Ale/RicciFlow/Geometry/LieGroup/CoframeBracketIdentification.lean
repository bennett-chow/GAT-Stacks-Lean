/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.MaurerCartan

/-! # Identification of the canonical bracket from a true coframe map -/

noncomputable section
open Manifold
open scoped Topology ContDiff Manifold
namespace LieGroup
variable {E F H M G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

set_option backward.isDefEq.respectTransparency false in
/-- A local diffeomorphism whose actual coframe pullback is negative left
Maurer--Cartan identifies the canonical tangent bracket as the negative
original coefficient bracket. All vector fields and differentials are the
actual ones. -/
theorem bracket_eq_neg_of_coframe_pullback
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] E)
    (hsmooth : ∀ v : E, ContMDiff I I.tangent ∞
      (fun x => (⟨x, (omega x).symm v⟩ : TangentBundle I M)))
    (B : E →L[ℝ] E →L[ℝ] E)
    (hbracket : ∀ u v : E, ∀ x : M,
      VectorField.mlieBracket I (fun y => (omega y).symm u)
        (fun y => (omega y).symm v) x = (omega x).symm (B u v))
    (f : G → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ f)
    (hform : ∀ g w, -omega (f g) (mfderiv 𝓘(ℝ, E) I f g w) = maurerCartan g w)
    (u v : GroupLieAlgebra 𝓘(ℝ, E) G) : ⁅u, v⁆ = -B u v := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) G :=
    IsManifold.of_le (n := ∞) (by simp)
  have hrel (a : E) : VectorField.mpullback 𝓘(ℝ, E) I f
      (fun x => (omega x).symm a) = mulInvariantVectorField (-a) := by
    funext g
    have h := hform g (mulInvariantVectorField (-a) g)
    rw [maurerCartan_mulInvariantVectorField] at h
    have hdf : mfderiv 𝓘(ℝ, E) I f g (mulInvariantVectorField (-a) g) =
        (omega (f g)).symm a := by
      apply (omega (f g)).injective
      rw [(omega (f g)).apply_symm_apply]
      exact neg_injective h
    change (mfderiv 𝓘(ℝ, E) I f g).inverse ((omega (f g)).symm a) = _
    rw [← hdf]
    obtain ⟨a, ha⟩ := hf.isInvertible_mfderiv (by simp) g
    rw [← ha, ContinuousLinearMap.inverse_equiv]
    exact a.symm_apply_apply _
  have hnat := VectorField.mpullback_mlieBracket
    ((hsmooth (-u)).mdifferentiableAt (x := f (1 : G)) (by simp))
    ((hsmooth (-v)).mdifferentiableAt (x := f (1 : G)) (by simp))
    ((hf (1 : G)).contMDiffAt) (by simp : minSmoothness ℝ 2 ≤ ∞)
  have hfields : VectorField.mlieBracket I (fun y => (omega y).symm (-u))
      (fun y => (omega y).symm (-v)) = (fun y => (omega y).symm (B u v)) := by
    funext x
    rw [hbracket]
    simp
  rw [hfields, hrel, hrel, hrel, neg_neg, neg_neg, mulInvariantVectorField_one] at hnat
  exact hnat.symm

end LieGroup
