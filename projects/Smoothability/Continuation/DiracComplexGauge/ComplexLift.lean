import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Smooth complex-linear one-forms whose real restrictions are prescribed. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace ContinuousLinearMap
variable {V W E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A smooth real one-form with complex-linear values near a point has a smooth complex
one-form representing that exact germ. The restriction equation determines every nearby value. -/
theorem exists_contDiffAt_complex_oneForm [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {A : V → W →L[ℝ] E →L[ℝ] F}
    {x : V} {n : ℕ∞ω} (hA : ContDiffAt ℝ n A x)
    (hcomplex : ∀ᶠ y in 𝓝 x, ∀ X : W, ∃ D : E →L[ℂ] F, D.restrictScalars ℝ = A y X) :
    ∃ D : V → W →L[ℝ] E →L[ℂ] F,
      ContDiffAt ℝ n D x ∧
      ∀ᶠ y in 𝓝 x, ∀ X : W, (D y X).restrictScalars ℝ = A y X := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let i : (E →L[ℂ] F) →L[ℝ] (E →L[ℝ] F) := restrictScalarsL ℂ E F ℝ ℝ
  have hi : Function.Injective i := by
    intro D C h
    apply ContinuousLinearMap.ext
    intro u
    exact congrArg (fun T : E →L[ℝ] F => T u) h
  obtain ⟨j, hj⟩ := i.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let J : (E →L[ℝ] F) →L[ℝ] (E →L[ℂ] F) := j.toContinuousLinearMap
  refine ⟨fun y => J.comp (A y), contDiffAt_const.clm_comp hA, ?_⟩
  filter_upwards [hcomplex] with y hy
  intro X
  obtain ⟨C, hC⟩ := hy X
  have hjC : J (i C) = C := congrArg (fun L : (E →L[ℂ] F) →ₗ[ℝ] (E →L[ℂ] F) => L C) hj
  change (J (A y X)).restrictScalars ℝ = A y X
  rw [← hC]
  exact congrArg (fun T : E →L[ℂ] F => T.restrictScalars ℝ) hjC

/-- Differentiating a complex one-form and restricting its scalars gives the derivative
of its prescribed real germ. No differentiability premise on the latter is needed. -/
theorem fderiv_complex_oneForm_restrictScalars
    {D : V → W →L[ℝ] E →L[ℂ] F} {A : V → W →L[ℝ] E →L[ℝ] F} {x : V}
    (hD : DifferentiableAt ℝ D x)
    (heq : ∀ᶠ y in 𝓝 x, ∀ Y : W, (D y Y).restrictScalars ℝ = A y Y)
    (X : V) (Y : W) :
    (fderiv ℝ D x X Y).restrictScalars ℝ = fderiv ℝ A x X Y := by
  let i : (E →L[ℂ] F) →L[ℝ] (E →L[ℝ] F) := restrictScalarsL ℂ E F ℝ ℝ
  let K : (W →L[ℝ] E →L[ℂ] F) →L[ℝ] (W →L[ℝ] E →L[ℝ] F) :=
    compL ℝ W (E →L[ℂ] F) (E →L[ℝ] F) i
  have hg : (fun y => K (D y)) =ᶠ[𝓝 x] A := by
    filter_upwards [heq] with y hy
    exact ContinuousLinearMap.ext (fun Z => hy Z)
  have hK : HasFDerivAt (fun T : W →L[ℝ] E →L[ℂ] F => K T) K (D x) :=
    K.hasFDerivAt
  have hKD : HasFDerivAt (fun y => K (D y)) (K.comp (fderiv ℝ D x)) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := V) (F := W →L[ℝ] E →L[ℂ] F)
      (G := W →L[ℝ] E →L[ℝ] F) x hK hD.hasFDerivAt
  have hd : fderiv ℝ A x = K.comp (fderiv ℝ D x) :=
    hg.fderiv_eq.symm.trans hKD.fderiv
  rw [hd]
  rfl

end ContinuousLinearMap
