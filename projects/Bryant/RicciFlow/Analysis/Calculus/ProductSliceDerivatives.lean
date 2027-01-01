/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Actual derivatives on a fixed left product slice -/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The actual derivative on a fixed left slice is the joint derivative
restricted to the left tangent summand. -/
theorem fderiv_left_slice_eq_comp_inl {f : E × F → G} {x : E} {y : F}
    (hf : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun z => f (z, y)) x =
      (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ E F) :=
  (hf.hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv

/-- The actual Hessian on a fixed left slice equals the joint Hessian on two
left tangent vectors. This identity uses local C2 regularity. -/
theorem hessian_left_slice_apply {f : E × F → G} {x : E} {y : F}
    (hf : ContDiffAt ℝ 2 f (x, y)) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => f (z, y))) x v w =
      fderiv ℝ (fderiv ℝ f) (x, y) (v, 0) (w, 0) := by
  have hnear : fderiv ℝ (fun z => f (z, y)) =ᶠ[𝓝 x]
      (fun z => (fderiv ℝ f (z, y)).comp (ContinuousLinearMap.inl ℝ E F)) := by
    have hh := (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
      (hf.eventually (by norm_num))
    filter_upwards [hh] with z hz
    exact fderiv_left_slice_eq_comp_inl (hz.differentiableAt (by norm_num))
  rw [hnear.fderiv_eq]
  have hp : HasFDerivAt (fun z : E => (z, y)) (ContinuousLinearMap.inl ℝ E F) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hd : HasFDerivAt (fun z => fderiv ℝ f (z, y))
      ((fderiv ℝ (fderiv ℝ f) (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp x hp
  have hh := (((ContinuousLinearMap.compL ℝ E (E × F) G).flip
    (ContinuousLinearMap.inl ℝ E F)).hasFDerivAt.comp x hd).fderiv
  change fderiv ℝ (fun z => (fderiv ℝ f (z, y)).comp
    (ContinuousLinearMap.inl ℝ E F)) x = _ at hh
  rw [hh]
  rfl
end RicciFlow.Analysis.Calculus
