/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.ODE.Flow.Complete
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative

/-! The actual autonomous flow transports its own vector field.
This identity identifies scalar time transport with spatial differentiation. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The differential of an actual complete autonomous flow transports its
own vector field. -/
theorem mfderiv_curveAt_vectorField
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (fun y => X y))
    (x : M) (t : ℝ) :
    mfderiv I I (fun y => curveAt (fun z => X z) hc y t) x (X x) =
      X (curveAt (fun z => X z) hc x t) := by
  let Φ := fun s y => curveAt (fun z => X z) hc y s
  have hsmooth := contMDiff_curveAt (fun z => X z) X.contMDiff hc
  have hslice : ContMDiff I I ∞ (Φ t) :=
    hsmooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hcurve := curveAt_integralCurve (fun z => X z) hc x
  have hcomm : (fun s => Φ t (Φ s x)) = fun s => Φ s (Φ t x) := by
    funext s
    change curveAt (fun z => X z) hc (curveAt (fun z => X z) hc x s) t =
      curveAt (fun z => X z) hc (curveAt (fun z => X z) hc x t) s
    rw [← curveAt_add _ (X.contMDiff.of_le (by simp)),
      ← curveAt_add _ (X.contMDiff.of_le (by simp)), add_comm]
  have hd := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := I)
    (f := fun s => Φ s x) (g := Φ t) (x := (0 : ℝ))
    (hslice.contMDiffAt.mdifferentiableAt (by simp)) (hcurve 0).mdifferentiableAt (1 : ℝ)
  have hvel (y : M) : mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s y) 0 (1 : ℝ) = X y := by
    rw [(curveAt_integralCurve (fun z => X z) hc y 0).mfderiv]
    change (1 : ℝ) • X (curveAt (fun z => X z) hc y 0) = X y
    rw [one_smul, curveAt_zero]
  change mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ t (Φ s x)) 0 (1 : ℝ) =
    mfderiv I I (Φ t) (Φ 0 x) (mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s x) 0 (1 : ℝ)) at hd
  rw [hcomm] at hd
  change mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s (Φ t x)) 0 (1 : ℝ) =
    mfderiv I I (Φ t) (Φ 0 x) (mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s x) 0 (1 : ℝ)) at hd
  rw [hvel, hvel, show Φ 0 x = x from curveAt_zero _ hc x] at hd
  exact hd.symm

/-- The time derivative of scalar transport by the actual flow is the
spatial action of the same vector field on the transported scalar. -/
theorem hasDerivAt_comp_curveAt_tangentSectionAction
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (fun y => X y))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) (t : ℝ) :
    HasDerivAt (fun s => f (curveAt (fun z => X z) hc x s))
      (tangentSectionAction X (fun y => f (curveAt (fun z => X z) hc y t)) x) t := by
  let Φ := fun s y => curveAt (fun z => X z) hc y s
  have hcurve := curveAt_integralCurve (fun z => X z) hc x
  have hd := Analysis.Calculus.hasDerivAt_comp_mfderiv_along I f (fun s => Φ s x) t
    (hf.contMDiffAt.mdifferentiableAt (by simp)) (hcurve t).mdifferentiableAt
  change HasDerivAt (fun s => f (Φ s x))
    (mfderiv I 𝓘(ℝ, ℝ) f (Φ t x) (mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s x) t (1 : ℝ))) t at hd
  rw [(hcurve t).mfderiv] at hd
  change HasDerivAt (fun s => f (Φ s x))
    (mfderiv I 𝓘(ℝ, ℝ) f (Φ t x)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ t x))) (1 : ℝ))) t at hd
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at hd
  have hsmooth := contMDiff_curveAt (fun z => X z) X.contMDiff hc
  have hslice : ContMDiff I I ∞ (Φ t) :=
    hsmooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hcomp := mfderiv_comp_apply (I := I) (I' := I) (I'' := 𝓘(ℝ, ℝ))
    (f := Φ t) (g := f) (x := x) (hf.contMDiffAt.mdifferentiableAt (by simp))
    (hslice.contMDiffAt.mdifferentiableAt (by simp)) (X x)
  rw [mfderiv_curveAt_vectorField X hc x t] at hcomp
  change mfderiv I 𝓘(ℝ, ℝ) (fun y => f (Φ t y)) x (X x) = _ at hcomp
  exact hd.congr_deriv hcomp.symm
end DifferentialGeometry.Analysis.ODE
