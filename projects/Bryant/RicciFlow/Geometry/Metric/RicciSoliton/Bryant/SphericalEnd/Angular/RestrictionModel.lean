/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.TensorNabla.Model.Tensor0S

/-! # The Gauss formula for differentiation of a restricted covariant tensor

In coordinates the immersion Hessian is the ordinary second derivative plus
the ambient Christoffel term minus the transported intrinsic Christoffel term.
Each covariant slot contributes one insertion of this defect.
-/

noncomputable section
open Function
open DifferentialGeometry DifferentialGeometry.TensorLieDeriv DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint.SphericalEnd
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- One covariant derivative of the pullback of an arbitrary covariant tensor,
in local vector-space coordinates, with the full second fundamental form term
in each input slot. The covariant derivatives use the indicated source and
target connection forms evaluated in the differentiating direction. -/
theorem covariantDerivative_pullback_model {r : ℕ} (φ : E → F)
    (A : F → Tensor0SModel r ℝ F) (z X : E) (V : Fin r → E)
    (Γ : E →L[ℝ] E) (Λ : F →L[ℝ] F) (hφ : ContDiffAt ℝ 2 φ z)
    (hA : DifferentiableAt ℝ A (φ z)) :
    let D := fderiv ℝ φ z
    let P (y : E) := (A (φ y)).compContinuousLinearMap (fun _ : Fin r => fderiv ℝ φ y)
    let W := fun i => D (V i)
    covariantDerivTensor0SModelAt r (fderiv ℝ P z X) Γ (P z) V =
      covariantDerivTensor0SModelAt r (fderiv ℝ A (φ z) (D X)) Λ (A (φ z)) W +
        ∑ i, A (φ z) (update W i
          (fderiv ℝ (fderiv ℝ φ) z X (V i) + Λ (W i) - D (Γ (V i)))) := by
  classical
  dsimp only
  rw [covariantDeriv_tensor0SModelAt_apply_slots, covariantDeriv_tensor0SModelAt_apply_slots]
  have hφ₁ := hφ.differentiableAt (by norm_num)
  have hφ₂ : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let D := fderiv ℝ φ z
  let W := fun i => D (V i)
  have hp := fderiv_continuousMultilinearMapCompContinuousLinearMap (f := A ∘ φ)
    (g := fun _ : Fin r => fderiv ℝ φ) (hA.comp z hφ₁) (fun _ => hφ₂)
  rw [show (fun y => (A (φ y)).compContinuousLinearMap (fun _ : Fin r => fderiv ℝ φ y)) =
    (fun y => ((A ∘ φ) y).compContinuousLinearMap (fun _ : Fin r => fderiv ℝ φ y)) from rfl,
    hp, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, add_apply,
    fderiv_comp z hA hφ₁, ContinuousLinearMap.comp_apply]
  change _ + ContinuousMultilinearMap.fderivCompContinuousLinearMap (A (φ z))
    (fun _ => D) (fun _ => fderiv ℝ (fderiv ℝ φ) z X) V - _ = _
  rw [ContinuousMultilinearMap.fderivCompContinuousLinearMap_apply]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hu (i : Fin r) (v : E) :
      (fun j => D (update V i v j)) = update W i (D v) := by
    funext j
    by_cases h : j = i <;> simp [W, h, Function.update]
  have hv (i : Fin r) : (fun j => update (fun _ : Fin r => D) i
      (fderiv ℝ (fderiv ℝ φ) z X) j (V j)) = update W i (fderiv ℝ (fderiv ℝ φ) z X (V i)) := by
    funext j
    by_cases h : j = i <;> simp [W, h, Function.update]
  change _ + (∑ i, (A (φ z)) (fun j => update (fun _ : Fin r => D) i
      (fderiv ℝ (fderiv ℝ φ) z X) j (V j))) -
      (∑ i, A (φ z) (fun j => D (update V i (Γ (V i)) j))) = _
  simp only [hu, hv, ContinuousMultilinearMap.map_update_sub,
    ContinuousMultilinearMap.map_update_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht : (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin r => D)
      ((fderiv ℝ A (φ z)) (D X))) V = (fderiv ℝ A (φ z) (D X)) W := rfl
  rw [ht]
  dsimp only [W, D]
  abel

end BryantBlueprint.SphericalEnd
