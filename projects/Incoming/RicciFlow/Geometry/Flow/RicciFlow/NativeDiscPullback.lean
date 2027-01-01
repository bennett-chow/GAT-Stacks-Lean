/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCores

/-! # Levi form under holomorphic changes of coordinates -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Pullback of the real quadratic form associated to ddᶜ.
Both entries use the same complex derivative. No invertibility
of the coordinate map is required. -/
def nativeDiscPullbackContract : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : E → F) (f : F → ℝ) (x : E),
    ContDiffAt ℂ 2 g x → ContDiffAt ℝ 2 f (g x) →
    ContDiffAt ℝ 2 (f ∘ g) x ∧
    ∀ v, nativeDiscLevi (f ∘ g) x v = nativeDiscLevi f (g x) (fderiv ℂ g x v)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem rotation_cancel (g : E → F) (x v : E) (hg : ContDiffAt ℂ 2 g x) :
    fderiv ℝ (fderiv ℝ g) x (Complex.I • v) (Complex.I • v) =
      -fderiv ℝ (fderiv ℝ g) x v v := by
  have h := hg.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  have hv := congrArg (fun T => T ![v, v]) h
  have hi := congrArg (fun T => T ![Complex.I • v, Complex.I • v]) h
  simp only [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv hi
  rw [← hi, ← hv]
  simp [smul_smul]

private theorem real_chain (g : E → F) (f : F → ℝ) (x v : E)
    (hg : ContDiffAt ℝ 2 g x) (hf : ContDiffAt ℝ 2 f (g x)) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x v v =
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v v) +
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x v) := by
  have hd := hg.differentiableAt (by decide)
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x]
      fun y => ((fderiv ℝ f ∘ g) y).comp (fderiv ℝ g y) := by
    filter_upwards [hg.eventually (by decide), hd.continuousAt.eventually
      (hf.eventually (by decide))] with y hy hz
    exact fderiv_comp y (hz.differentiableAt (by decide)) (hy.differentiableAt (by decide))
  have hdf := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hdg := (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  rw [he.fderiv_eq, fderiv_clm_comp (hdf.comp x hd) hdg, fderiv_comp x hdf hd]
  rfl

/-- Holomorphic second derivatives in the two orthogonal
directions are opposite, so the acceleration terms cancel. -/
theorem native_disc_pullback : nativeDiscPullbackContract := by
  intro E F _ _ _ _ g f x hg hf
  have hr := hg.restrict_scalars ℝ
  refine ⟨hf.comp x hr, ?_⟩
  intro v
  have hd := (hg.differentiableAt (by decide)).fderiv_restrictScalars ℝ
  unfold nativeDiscLevi
  dsimp only
  rw [real_chain g f x v hr hf, real_chain g f x (Complex.I • v) hr hf,
    rotation_cancel g x v hg, map_neg, hd]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
