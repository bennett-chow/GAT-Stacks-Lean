/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeStrictDisk

/-! # Both slots in the affine Hessian formula -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The affine map need not be injective or surjective. -/
def nativeAffineHessianContract : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → ℝ) (y : E) (L : F →L[ℝ] E) (z : F),
    ContDiffAt ℝ 2 f (y + L z) →
    let u := fun t => f (y + L t)
    ContDiffAt ℝ 2 u z ∧ ∀ v w : F,
      fderiv ℝ (fderiv ℝ u) z v w = fderiv ℝ (fderiv ℝ f) (y + L z) (L v) (L w)

/-- Differentiate the first derivative on a neighborhood, with
precomposition by the same continuous linear map throughout. -/
theorem native_affine_hessian : nativeAffineHessianContract := by
  intro E F _ _ _ _ f y L z hf
  let A := fun t => y + L t
  have hA (t : F) : HasFDerivAt A L t := L.hasFDerivAt.const_add y
  have hC : ContDiff ℝ 2 A := contDiff_const.add L.contDiff
  refine ⟨hf.comp z hC.contDiffAt, ?_⟩
  let B := (ContinuousLinearMap.compL ℝ F E ℝ).flip L
  have he : fderiv ℝ (f ∘ A) =ᶠ[𝓝 z] B ∘ fderiv ℝ f ∘ A := by
    have hn : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 2 f (A t) :=
      (hA z).continuousAt.eventually (hf.eventually (by simp))
    filter_upwards [hn] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp t (hA t)).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (A z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  intro v w
  change fderiv ℝ (fderiv ℝ (f ∘ A)) z v w = _
  rw [he.fderiv_eq, (B.hasFDerivAt.comp z (hd.hasFDerivAt.comp z (hA z))).fderiv]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
