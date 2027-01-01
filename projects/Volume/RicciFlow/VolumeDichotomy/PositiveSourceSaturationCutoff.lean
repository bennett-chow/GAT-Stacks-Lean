/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceSaturation
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoff

/-! # Squared canonical cutoff errors in the saturated positive-source test -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem positiveSourceSaturation_squared_cutoff_residual
    (g : SmoothRiemannianMetric I M) {ζ : ℝ → M → ℝ} {t : ℝ}
    (hζ : ContMDiff I 𝓘(ℝ) ∞ (ζ t)) (x : M)
    (htζ : DifferentiableAt ℝ (fun s => ζ s x) t) :
    deriv (fun s => (ζ s x)^2) t -
        laplacian (LeviCivita g) g (fun y => (ζ t y)^2) x =
      2*ζ t x*(deriv (fun s => ζ s x) t - laplacian (LeviCivita g) g (ζ t) x) -
        2*normGradSqFun g (ζ t) x := by
  have hm := hζ.mdifferentiable (by simp)
  have hg := (gradientFun_contMDiffAt g (x₀ := x) hζ.contMDiffAt).mdifferentiableAt (by simp)
  have hlap := laplacian_mul (LeviCivita g) g hm hm hg hg
    ((hm x).smul_section hg) ((hm x).smul_section hg)
  simp only [pow_two]
  have hd := (htζ.hasDerivAt.mul htζ.hasDerivAt).deriv
  change deriv (fun s => ζ s x * ζ s x) t = _ at hd
  rw [hd, hlap]
  simp only [gradient_eq_gradFun, ← normGradSqFun_def]
  ring

/-- The true squared-cutoff residual and the square-completion cost use
only the original cutoff's residual and its squared gradient. -/
theorem positiveSourceSaturation_squared_cutoff_error_le
    (g : SmoothRiemannianMetric I M) {ζ : ℝ → M → ℝ} {t C : ℝ}
    (hζ : ContMDiff I 𝓘(ℝ) ∞ (ζ t)) (x : M)
    (htζ : DifferentiableAt ℝ (fun s => ζ s x) t) (hbound : |ζ t x| ≤ 1)
    (hgrad : normGradSqFun g (ζ t) x ≤ C)
    (hres : |deriv (fun s => ζ s x) t - laplacian (LeviCivita g) g (ζ t) x| ≤ C) :
    |deriv (fun s => (ζ s x)^2) t -
        laplacian (LeviCivita g) g (fun y => (ζ t y)^2) x| +
      4*normGradSqFun g (ζ t) x ≤ 8*C := by
  rw [positiveSourceSaturation_squared_cutoff_residual g hζ x htζ]
  have hn := normGradSqFun_nonneg g (ζ t) x
  have ha := abs_sub
    (2*ζ t x*(deriv (fun s => ζ s x) t - laplacian (LeviCivita g) g (ζ t) x))
    (2*normGradSqFun g (ζ t) x)
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hn] at ha
  have hb := mul_le_mul_of_nonneg_right hbound
    (abs_nonneg (deriv (fun s => ζ s x) t - laplacian (LeviCivita g) g (ζ t) x))
  nlinarith only [ha,hb,hgrad,hres]

/-- A residual and gradient bound of size `C` for the original cutoff
give a positive-source error of size `8LC`, independently of `U`. -/
theorem positiveSourceSaturation_cutoff_supersolution_of_bounds
    (g : SmoothRiemannianMetric I M) {U ζ : ℝ → M → ℝ} {t L Q C : ℝ} (hL : 0 < L)
    (hU : ContMDiff I 𝓘(ℝ) ∞ (U t)) (hζ : ContMDiff I 𝓘(ℝ) ∞ (ζ t))
    (x : M) (htU : DifferentiableAt ℝ (fun s => U s x) t)
    (htζ : DifferentiableAt ℝ (fun s => ζ s x) t) (hU0 : 0 ≤ U t x)
    (hsource : Q ≤ deriv (fun s => U s x) t - laplacian (LeviCivita g) g (U t) x)
    (hbound : |ζ t x| ≤ 1) (hgrad : normGradSqFun g (ζ t) x ≤ C)
    (hres : |deriv (fun s => ζ s x) t - laplacian (LeviCivita g) g (ζ t) x| ≤ C) :
    (ζ t x)^2 * positiveSourceSaturationSlope L (U t x) * Q - 8*L*C ≤
      deriv (fun s => (ζ s x)^2 * positiveSourceSaturation L (U s x)) t -
        laplacian (LeviCivita g) g
          (fun y => (ζ t y)^2 * positiveSourceSaturation L (U t y)) x := by
  have hb := positiveSourceSaturation_cutoff_supersolution g hL hU hζ x htU htζ hU0 hsource
  have hc := mul_le_mul_of_nonneg_left
    (positiveSourceSaturation_squared_cutoff_error_le g hζ x htζ hbound hgrad hres) hL.le
  dsimp only at hb
  nlinarith only [hb,hc]

end RicciFlow.VolumeDichotomy
