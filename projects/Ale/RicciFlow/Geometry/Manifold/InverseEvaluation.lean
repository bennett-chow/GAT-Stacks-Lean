/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InvariantTangent
import RicciFlow.Geometry.Manifold.TransformationCoframe

/-! # Left invariance of the actual inverse-evaluation coframe -/

noncomputable section
open Manifold
open scoped ContDiff Manifold
namespace Homeomorph
variable {R E F H M : Type*}
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
/-- The true pullback of the original coframe by inverse orbit evaluation
is left invariant when evaluation differentials are independent of the
initial point. Its normalization is retained at the identity. -/
theorem coframe_inverse_evaluation_mulInvariantVectorField
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
    (G : Subgroup (M ≃ₜ M)) [TopologicalSpace G] [ChartedSpace R G]
    [LieGroup 𝓘(ℝ, R) ∞ G] (p₀ : M)
    (heval : ∀ p, ContMDiff 𝓘(ℝ, R) I ∞ (fun g : G => (g : M ≃ₜ M) p))
    (hcoeff : ∀ g : G, ∀ p : M,
      (omega ((g : M ≃ₜ M) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun h : G => (h : M ≃ₜ M) p) g) =
      (omega ((g : M ≃ₜ M) p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun h : G => (h : M ≃ₜ M) p₀) g))
    (g : G) (v : GroupLieAlgebra 𝓘(ℝ, R) G) :
    omega (((g⁻¹ : G) : M ≃ₜ M) p₀)
      (mfderiv 𝓘(ℝ, R) I (fun h : G => ((h⁻¹ : G) : M ≃ₜ M) p₀) g
        (mulInvariantVectorField v g)) =
    omega p₀ (mfderiv 𝓘(ℝ, R) I
      (fun h : G => ((h⁻¹ : G) : M ≃ₜ M) p₀) 1 v) := by
  let evalInv : G → M := fun h => ((h⁻¹ : G) : M ≃ₜ M) p₀
  have hi : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, R) ∞ (fun h : G => h⁻¹) := contMDiff_inv _ _
  have hF : ContMDiff 𝓘(ℝ, R) I ∞ evalInv :=
    (heval p₀).comp (f := fun h : G => h⁻¹) hi
  have hfun : (fun h : G => evalInv (g * h)) =
      (fun h => ((h⁻¹ : G) : M ≃ₜ M) (evalInv g)) := by
    funext h
    simp only [evalInv, mul_inv_rev]
    rfl
  have hleft : mfderiv 𝓘(ℝ, R) I (fun h : G => evalInv (g * h)) 1 v =
      mfderiv 𝓘(ℝ, R) I evalInv g (mulInvariantVectorField v g) := by
    have h := mfderiv_comp (1 : G) (hF.mdifferentiableAt (by simp))
      ((contMDiff_mul_left (I := 𝓘(ℝ, R)) (n := ∞) (a := g)).mdifferentiableAt (by simp))
    rw [mul_one] at h
    exact congrArg (fun A : R →L[ℝ] F => A v) h
  have hchain (p : M) : mfderiv 𝓘(ℝ, R) I
      (fun h : G => ((h⁻¹ : G) : M ≃ₜ M) p) 1 =
      (mfderiv 𝓘(ℝ, R) I (fun h : G => (h : M ≃ₜ M) p) 1).comp
        (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun h : G => h⁻¹) 1) := by
    have h := mfderiv_comp (1 : G) ((heval p).mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))
    rw [inv_one] at h
    exact h
  rw [← hleft, hfun, hchain (evalInv g), hchain p₀]
  exact congrArg (fun A : R →L[ℝ] E =>
    A (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun h : G => h⁻¹) 1 v)) (hcoeff 1 (evalInv g))

end Homeomorph
