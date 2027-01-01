/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import RicciFlow.Geometry.Flow.RicciFlow.NativePullbackTrace

/-! # Real Hessian on a complex affine line -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Real derivatives of the scalar slice along a complex line.
The second identity is evaluated on all pairs of real directions. -/
def nativeSliceHessianContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E → ℝ) (x d : E),
    ContDiffAt ℝ 2 v x →
    let g := fun z : ℂ => v (x + z • d)
    ContDiffAt ℝ 2 g 0 ∧
    ∀ z w : ℂ, fderiv ℝ (fderiv ℝ g) 0 z w = fderiv ℝ (fderiv ℝ v) x (z • d) (w • d)

/-- Precomposition by the linear part of the chart line is
itself a continuous linear operator on first derivatives. -/
theorem native_slice_hessian : nativeSliceHessianContract := by
  intro E _ _ v x d hv g
  let A : ℂ →L[ℝ] E := ((ContinuousLinearMap.id ℂ ℂ).smulRight d).restrictScalars ℝ
  let u := fun z => x + A z
  let T := (ContinuousLinearMap.compL ℝ ℂ E ℝ).flip A
  have h0 : u 0 = x := by simp [u]
  have hu (z : ℂ) : HasFDerivAt u A z := (hasFDerivAt_const_add_iff x).mpr A.hasFDerivAt
  have hv' : ContDiffAt ℝ 2 v (u 0) := h0.symm ▸ hv
  have hc : ContDiff ℝ 2 u := contDiff_const.add A.contDiff
  refine ⟨hv'.comp 0 hc.contDiffAt, ?_⟩
  have he : fderiv ℝ g =ᶠ[𝓝 0] T ∘ (fderiv ℝ v ∘ u) := by
    filter_upwards [(hu 0).continuousAt.eventually (hv'.eventually (by norm_num))] with z hz
    exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z (hu z)).fderiv
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ v) (u 0) := hv'.fderiv_right (by norm_num)
  have hd := (h2.differentiableAt (by norm_num)).hasFDerivAt.comp 0 (hu 0)
  have hh := (T.hasFDerivAt.comp 0 hd).congr_of_eventuallyEq he
  intro z w
  rw [hh.fderiv, h0]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
