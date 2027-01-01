/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineComponent

/-! # Parallel affine extensions at a fixed chart point -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The connection at z is frozen before extending v to
nearby points. This is an affine field on the whole model. -/
def nativeParallelField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z v p : E) : E :=
  v - nativeKahlerGamma G z v (p - z)

/-- The extension has the required constant derivative.
Its squared length has zero first derivative at contact. -/
def nativeParallelAffineContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
    ∀ z ∈ U, ∀ v : E,
      let u := nativeParallelField G z v
      let N := fun p => G p (u p) (u p)
      u z = v ∧ nativeAffineJet u (-nativeKahlerGamma G z v) ∧
        ContDiffAt ℝ ∞ N z ∧ fderiv ℝ N z = 0

open private affine_regular from RicciFlow.Geometry.Flow.RicciFlow.NativeAffineProduct
open private field_deriv from RicciFlow.Geometry.Flow.RicciFlow.NativeAffineComponent

/-- Take the actual connection at z for the constant derivative.
Symmetry puts the prescribed vector into its fixed slot, and the
metric derivative then cancels with both field derivatives. -/
theorem native_parallel_affine : nativeParallelAffineContract := by
  intro E _ _ _ U G h z hz v u N
  let Γ := nativeKahlerGamma G z
  obtain ⟨_, _, hs, hj, hm, _⟩ := native_kahler_connection E U G h z hz
  have h₀ : u z = v := by simp [u, nativeParallelField]
  have hu : nativeAffineJet u (-Γ v) := by
    constructor
    · intro p
      have hd := (Γ v).hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const z)
      exact (hd.const_sub v).congr_fderiv (by ext; simp)
    · intro a
      change -(nativeKahlerGamma G z v (Complex.I • a)) =
        Complex.I • (-(nativeKahlerGamma G z v a))
      rw [hj, smul_neg]
  have ha := (affine_regular u _ hu.1).contDiffAt (x := z)
  have hg := (h.2 z hz).1
  refine ⟨h₀, hu, (hg.clm_apply ha).clm_apply ha, ?_⟩
  ext a
  unfold N
  rw [field_deriv G z (hg.differentiableAt (by simp)) u u _ _ hu hu,
    h₀, hm, hs a v, neg_apply, map_neg (G z), neg_apply, map_neg]
  dsimp only [Γ]
  change _ = (0 : ℝ)
  ring

end DifferentialGeometry.PDE.RicciFlow
end
