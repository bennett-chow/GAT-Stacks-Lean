/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAnalyticDet

/-! # Affine operations on the real Levi form -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The original potential, the pole, and the height enter
the barrier only through affine combinations at each clock. -/
def nativeDiscAffineLeviContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : E → ℝ) (p : E) (c d : ℝ),
    ContDiffAt ℝ 2 f p → ContDiffAt ℝ 2 g p →
    let u := fun z => f z + c * g z + d
    ContDiffAt ℝ 2 u p ∧
    ∀ v, nativeDiscLevi u p v = nativeDiscLevi f p v + c * nativeDiscLevi g p v

/-- Differentiate the affine combination in a neighborhood,
then differentiate the resulting operator field at p. -/
theorem native_disc_affine_levi : nativeDiscAffineLeviContract := by
  intro E _ _ f g p c d hf hg u
  refine ⟨(hf.add (contDiffAt_const.mul hg)).add contDiffAt_const, ?_⟩
  intro v
  have hd : fderiv ℝ u =ᶠ[𝓝 p] fderiv ℝ f + c • fderiv ℝ g := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with x hx hy
    change fderiv ℝ (fun z => (f + c • g) z + d) x = _
    have hc : DifferentiableAt ℝ (c • g) x := (hy.differentiableAt (by decide)).const_smul c
    rw [fderiv_add_const, fderiv_add (hx.differentiableAt (by decide)) hc,
      fderiv_const_smul_field]
    rfl
  have hf' := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hg' := (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hc : DifferentiableAt ℝ (c • fderiv ℝ g) p := hg'.const_smul c
  unfold nativeDiscLevi
  dsimp only
  rw [hd.fderiv_eq, fderiv_add hf' hc, fderiv_const_smul_field]
  simp only [add_apply, Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
