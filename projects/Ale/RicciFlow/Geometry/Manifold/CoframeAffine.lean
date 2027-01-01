/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeVectorField
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Topology.Homeomorph.Defs

/-! # The actual group of affine transformations of a parallelism

Members are global homeomorphisms smooth in both directions whose actual
differential transports the prescribed coframe by one constant linear
equivalence. This definition does not put a Lie group topology on this group.
-/

noncomputable section
open Manifold
open scoped Topology ContDiff Manifold
namespace Homeomorph
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
/-- The subgroup of actual smooth global coframe-affine transformations.
The multiplication is ordinary composition, so the integrating group for
inverse-coframe fields will use its opposite. -/
def coframeAffineSubgroup (omega : ∀ p : M, TangentSpace I p ≃L[ℝ] E) :
    Subgroup (M ≃ₜ M) where
  carrier := {g : M ≃ₜ M | ContMDiff I I ∞ g ∧ ContMDiff I I ∞ (g⁻¹ : M ≃ₜ M) ∧
    ∃ A : E ≃L[ℝ] E, ∀ p : M,
      (omega (g p)).toContinuousLinearMap.comp (mfderiv I I g p) =
        A.toContinuousLinearMap.comp (omega p).toContinuousLinearMap}
  one_mem' := by
    refine ⟨contMDiff_id, contMDiff_id, ContinuousLinearEquiv.refl ℝ E, ?_⟩
    intro p
    change (omega p).toContinuousLinearMap.comp (mfderiv I I id p) = _
    rw [mfderiv_id]
    rfl
  mul_mem' := by
    rintro g h ⟨hg, hgi, A, hA⟩ ⟨hh, hhi, C, hC⟩
    refine ⟨hg.comp hh, ?_, C.trans A, ?_⟩
    · rw [mul_inv_rev]
      exact hhi.comp hgi
    · intro p
      have hd := mfderiv_comp p (hg.mdifferentiableAt (by simp))
        (hh.mdifferentiableAt (by simp))
      change (omega (g (h p))).toContinuousLinearMap.comp
        (mfderiv I I (g ∘ h) p) = _
      rw [hd, ← ContinuousLinearMap.comp_assoc, hA (h p),
        ContinuousLinearMap.comp_assoc, hC p, ← ContinuousLinearMap.comp_assoc]
      rfl
  inv_mem' := by
    rintro g ⟨hg, hgi, A, hA⟩
    refine ⟨hgi, ?_, A.symm, ?_⟩
    · simpa only [inv_inv] using hg
    · intro p
      have hid : (g ∘ (g⁻¹ : M ≃ₜ M) : M → M) = id := by
        funext y
        exact g.apply_symm_apply y
      have hcancel : (mfderiv I I g (g⁻¹ p)).comp (mfderiv I I (g⁻¹ : M ≃ₜ M) p) =
          ContinuousLinearMap.id ℝ F := by
        rw [← mfderiv_comp p (hg.mdifferentiableAt (by simp))
          (hgi.mdifferentiableAt (by simp)), hid, mfderiv_id]
        rfl
      ext u
      apply A.injective
      change A (omega (g⁻¹ p) (mfderiv I I (g⁻¹ : M ≃ₜ M) p u)) =
        A (A.symm (omega p u))
      rw [A.apply_symm_apply]
      have he := congrArg (fun T : F →L[ℝ] E =>
        T (mfderiv I I (g⁻¹ : M ≃ₜ M) p u)) (hA (g⁻¹ p))
      change omega (g (g⁻¹ p))
        (mfderiv I I g (g⁻¹ p) (mfderiv I I (g⁻¹ : M ≃ₜ M) p u)) =
        A (omega (g⁻¹ p) (mfderiv I I (g⁻¹ : M ≃ₜ M) p u)) at he
      have hcancelu := congrArg (fun T : F →L[ℝ] F => T u) hcancel
      change mfderiv I I g (g⁻¹ p) (mfderiv I I (g⁻¹ : M ≃ₜ M) p u) = u at hcancelu
      rw [hcancelu] at he
      have hpoint : g (g⁻¹ p) = p := g.apply_symm_apply p
      exact he.symm.trans (congrArg (fun y : M => omega y u) hpoint)

end Homeomorph
