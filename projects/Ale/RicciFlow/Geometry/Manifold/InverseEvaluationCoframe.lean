/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.InverseEvaluation
import RicciFlow.Geometry.LieGroup.InverseTangent
import RicciFlow.Geometry.LieGroup.MaurerCartan

/-! # The exact sign of the inverse-evaluation Maurer--Cartan form -/

noncomputable section
open Manifold
open scoped ContDiff Manifold
namespace Homeomorph
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
/-- The negative original coframe pulls back by actual inverse evaluation
to the canonical left Maurer--Cartan form. The sign is forced by the actual
inversion differential and the specified original tangent normalization. -/
theorem neg_coframe_inverse_evaluation_eq_maurerCartan
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
    (G : Subgroup (M ≃ₜ M)) [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (p₀ : M)
    (heval : ∀ p, ContMDiff 𝓘(ℝ, E) I ∞ (fun g : G => (g : M ≃ₜ M) p))
    (hcoeff : ∀ g : G, ∀ p : M,
      (omega ((g : M ≃ₜ M) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, E) I (fun h : G => (h : M ≃ₜ M) p) g) =
      (omega ((g : M ≃ₜ M) p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, E) I (fun h : G => (h : M ≃ₜ M) p₀) g))
    (hnorm : ∀ v : E, omega p₀
      (mfderiv 𝓘(ℝ, E) I (fun h : G => (h : M ≃ₜ M) p₀) 1 v) = v)
    (g : G) (w : TangentSpace 𝓘(ℝ, E) g) :
    -omega (((g⁻¹ : G) : M ≃ₜ M) p₀)
      (mfderiv 𝓘(ℝ, E) I (fun h : G => ((h⁻¹ : G) : M ≃ₜ M) p₀) g w) =
      LieGroup.maurerCartan g w := by
  obtain ⟨v, rfl⟩ := (LieGroup.leftTranslateTangentEquiv (I := 𝓘(ℝ, E)) g).surjective w
  rw [LieGroup.leftTranslateTangentEquiv_apply,
    coframe_inverse_evaluation_mulInvariantVectorField omega G p₀ heval hcoeff,
    LieGroup.maurerCartan_mulInvariantVectorField]
  have h := mfderiv_comp (1 : G) ((heval p₀).mdifferentiableAt (by simp))
    ((contMDiff_inv (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt (by simp))
  rw [inv_one, LieGroup.mfderiv_inv_one] at h
  have hh := congrArg (fun A : E →L[ℝ] F => -omega p₀ (A v)) h
  change -omega p₀ (mfderiv 𝓘(ℝ, E) I
    (fun h : G => ((h⁻¹ : G) : M ≃ₜ M) p₀) 1 v) =
    -omega p₀ (mfderiv 𝓘(ℝ, E) I (fun h : G => (h : M ≃ₜ M) p₀) 1 (-v)) at hh
  rw [hnorm, neg_neg] at hh
  exact hh

end Homeomorph
