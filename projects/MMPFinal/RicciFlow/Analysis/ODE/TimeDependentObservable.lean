/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Time-dependent observables on actual integral curves

Joint smoothness supplies the time derivative; the curve ODE supplies
the spatial transport term. No diagonal derivative is assumed.
-/

noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Differentiate a jointly smooth scalar observable along an actual integral curve. -/
theorem hasDerivAt_timeDependent_comp_integralCurve
    (g : SmoothRiemannianMetric I M)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2))
    {v : (x : M) → TangentSpace I x} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ v) (t : ℝ) :
    HasDerivAt (fun s => ρ s (γ s))
      (deriv (fun s => ρ s (γ t)) t +
        g.inner (γ t) (gradientFun g (ρ t) (γ t)) (v (γ t))) t := by
  have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => ρ s (γ t)) :=
    hρ.comp (contMDiff_id.prodMk contMDiff_const)
  have htime := ((contMDiff_iff_contDiff.mp ht).differentiable (by simp) t).hasDerivAt
  have h := DifferentialGeometry.Analysis.Calculus.hasDerivAt_along_curve g
    (hρ.mdifferentiableAt (by simp)) (hγ t).mdifferentiableAt htime
  rw [(hγ t).mfderiv] at h
  apply h.congr_deriv
  change _ + g.inner (γ t) (gradientFun g (ρ t) (γ t)) ((1 : ℝ) • v (γ t)) = _
  rw [one_smul]
end DifferentialGeometry.Analysis.ODE

