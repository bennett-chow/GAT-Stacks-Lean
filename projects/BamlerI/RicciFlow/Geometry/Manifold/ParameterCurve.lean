/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import RicciFlow.Geometry.Manifold.ParameterDerivatives
/-!
# Chain rule with a real parameter and a manifold curve
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.Analysis.Calculus
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Chain rule separating a real parameter and an actual manifold curve. -/
theorem hasDerivAt_along_parameter_curve
    (F : ℝ × M → ℝ) (α : ℝ → ℝ) (γ : ℝ → M) {r A D : ℝ}
    (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) F (α r, γ r))
    (hα : HasDerivAt α A r) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ r)
    (hD : HasDerivAt (fun q => F (q, γ r)) D (α r)) :
    HasDerivAt (fun q => F (α q, γ q))
      (A * D + mvfderiv I (fun x => F (α r, x)) (γ r)
        (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))) r := by
  have h := hasDerivAt_comp_mfderiv_along (𝓘(ℝ, ℝ).prod I) F
    (fun q => (α q, γ q)) r hF (hα.differentiableAt.mdifferentiableAt.prodMk hγ)
  apply h.congr_deriv
  change mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) F (α r, γ r)
    (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun q => (α q, γ q)) r (1 : ℝ)) = _
  rw [mfderiv_prodMk hα.differentiableAt.mdifferentiableAt hγ]
  change mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) F (α r, γ r)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α r (1 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) = _
  erw [mfderiv_prod_eq_add_apply hF]
  have hfirst : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α r (1 : ℝ) = A := by
    rw [mfderiv_eq_fderiv]
    rw [hα.hasFDerivAt.fderiv]
    change 1 * A = A
    exact one_mul A
  rw [hfirst]
  have hpart : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun q => F (q, γ r)) (α r) A = A * D := by
    rw [mfderiv_eq_fderiv]
    rw [hD.hasFDerivAt.fderiv]
    change A * D = A * D
    rfl
  rw [hpart]
  rfl
end DifferentialGeometry.Analysis.Calculus
