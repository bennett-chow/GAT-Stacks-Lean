/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Parabolic scaling of heat residuals on their actual time domains -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Positive parabolic scaling multiplies a heat residual by amplitude
divided by metric scale. The time derivative is taken within the supplied
domains, so the identity also applies at one-sided time endpoints. Spatial
C2 regularity suffices; no kernel, flow or metric-family regularity is used. -/
theorem heat_residualWithin_rescaled
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    {c : ℝ} (hc : 0 < c) (t₀ A t : ℝ) (x : M) {J J' : Set ℝ}
    (hJ' : UniqueDiffWithinAt ℝ J' t)
    (hmaps : MapsTo (fun s : ℝ => t₀ + s / c) J' J)
    (hu : ContMDiff I 𝓘(ℝ) 2 (u (t₀ + t / c)))
    (ht : DifferentiableWithinAt ℝ (fun s => u s x) J (t₀ + t / c)) :
    derivWithin (fun s => A * u (t₀ + s / c) x) J' t -
      laplacian (LeviCivita (scaleMetric c hc g)) (scaleMetric c hc g)
        (fun y => A * u (t₀ + t / c) y) x =
      (A / c) * (derivWithin (fun s => u s x) J (t₀ + t / c) -
        laplacian (LeviCivita g) g (u (t₀ + t / c)) x) := by
  have hd := ((ht.hasDerivWithinAt).comp t
    ((((hasDerivAt_id t).div_const c).const_add t₀).hasDerivWithinAt) hmaps).const_mul A
  have hder : derivWithin (fun s => A * u (t₀ + s / c) x) J' t =
      A * (derivWithin (fun s => u s x) J (t₀ + t / c) * c⁻¹) := by
    simpa only [Function.comp_def, id_eq, one_div] using hd.derivWithin hJ'
  have hgrad := (gradientFun_contMDiffAt_one g (x₀ := x)
    hu.contMDiffAt).mdifferentiableAt (by norm_num)
  have hscaled : ContMDiff I 𝓘(ℝ) 2 (fun y => A * u (t₀ + t / c) y) :=
    contMDiff_const.mul hu
  have hgradScaled := (gradientFun_contMDiffAt_one g (x₀ := x)
    hscaled.contMDiffAt).mdifferentiableAt (by norm_num)
  have hlap : laplacian (LeviCivita (scaleMetric c hc g)) (scaleMetric c hc g)
      (fun y => A * u (t₀ + t / c) y) x =
        c⁻¹ * (A * laplacian (LeviCivita g) g (u (t₀ + t / c)) x) := by
    have hscale : laplacian (LeviCivita (scaleMetric c hc g)) (scaleMetric c hc g)
        (fun y => A * u (t₀ + t / c) y) x =
          c⁻¹ * laplacian (LeviCivita g) g (fun y => A * u (t₀ + t / c) y) x := by
      simp only [LeviCivita_eq_leviCivitaConnectionOfMetric, lcConn_scaleMetric]
      exact laplacian_scaleMetric c hc _ _ hgradScaled
    rw [hscale]
    have hmul := laplacian_const_smul (LeviCivita g) g A
      (fun y => hu.mdifferentiableAt (by norm_num) (x := y)) hgrad
    have he : A • u (t₀ + t / c) = (fun y => A * u (t₀ + t / c) y) := by
      funext y
      rfl
    rw [he] at hmul
    exact congrArg (fun z : ℝ => c⁻¹ * z) hmul
  rw [hder, hlap]
  ring

/-- The ordinary-derivative specialization at a time where the original
function is differentiable. No regularity outside that time is presumed. -/
theorem heat_residual_rescaled
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    {c : ℝ} (hc : 0 < c) (t₀ A t : ℝ) (x : M)
    (hu : ContMDiff I 𝓘(ℝ) 2 (u (t₀ + t / c)))
    (ht : DifferentiableAt ℝ (fun s => u s x) (t₀ + t / c)) :
    deriv (fun s => A * u (t₀ + s / c) x) t -
      laplacian (LeviCivita (scaleMetric c hc g)) (scaleMetric c hc g)
        (fun y => A * u (t₀ + t / c) y) x =
      (A / c) * (deriv (fun s => u s x) (t₀ + t / c) -
        laplacian (LeviCivita g) g (u (t₀ + t / c)) x) := by
  simpa only [derivWithin_univ] using
    heat_residualWithin_rescaled g u hc t₀ A t x uniqueDiffWithinAt_univ
      (mapsTo_univ _ _) hu ht.differentiableWithinAt

end RicciFlow.Analysis.Parabolic
