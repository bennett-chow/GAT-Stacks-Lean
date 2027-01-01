/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationCalculus
import Mathlib.Tactic

/-! # Compact-test differential inequality without growth or energy premises -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The bounded saturation with the actual squared cutoff obeys the
positive-source inequality. Spatial rows are smooth and only the two
time-line derivatives are required; no joint regularity is assumed.
Square completion eliminates the unknown gradient energy of `U`. -/
theorem positiveSourceSaturation_cutoff_supersolution
    (g : SmoothRiemannianMetric I M) {U ζ : ℝ → M → ℝ} {t L Q : ℝ} (hL : 0 < L)
    (hU : ContMDiff I 𝓘(ℝ) ∞ (U t)) (hζ : ContMDiff I 𝓘(ℝ) ∞ (ζ t))
    (x : M) (htU : DifferentiableAt ℝ (fun s => U s x) t)
    (htζ : DifferentiableAt ℝ (fun s => ζ s x) t) (hU0 : 0 ≤ U t x)
    (hsource : Q ≤ deriv (fun s => U s x) t - laplacian (LeviCivita g) g (U t) x) :
    let χ := fun s y => (ζ s y)^2
    let V := fun s y => positiveSourceSaturation L (U s y)
    let e := positiveSourceSaturationSlope L (U t x)
    χ t x * e * Q -
        L * |deriv (fun s => χ s x) t - laplacian (LeviCivita g) g (χ t) x| -
        4*L*normGradSqFun g (ζ t) x ≤
      deriv (fun s => χ s x * V s x) t -
        laplacian (LeviCivita g) g (fun y => χ t y * V t y) x := by
  intro χ V e
  let R := deriv (fun s => χ s x) t - laplacian (LeviCivita g) g (χ t) x
  let A := normGradSqFun g (U t) x
  let P := normGradSqFun g (ζ t) x
  let c := g.inner x (gradientFun g (ζ t) x) (gradientFun g (U t) x)
  have he : e ∈ Ioc 0 1 := positiveSourceSaturationSlope_mem_Ioc hL hU0
  have hVbound : V t x ∈ Icc 0 L := positiveSourceSaturation_mem_Icc hL hU0
  have hmain := mul_le_mul_of_nonneg_left hsource
    (mul_nonneg (sq_nonneg (ζ t x)) he.1.le)
  have hsquare : -4*L*P ≤ (ζ t x)^2/L*A - 4*ζ t x*c :=
    positiveSourceSaturation_metric_square g x
      (gradientFun g (U t) x) (gradientFun g (ζ t) x) (ζ t x) hL
  have hsm := mul_le_mul_of_nonneg_left hsquare he.1.le
  have hcut : -L*|R| ≤ V t x*R := by
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le R) hVbound.1
    have h2 := mul_le_mul_of_nonneg_right hVbound.2 (abs_nonneg R)
    nlinarith only [h1,h2]
  have hP : 0 ≤ P := normGradSqFun_nonneg g (ζ t) x
  have hgrad := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hP he.2)
    (show 0 ≤ 4*L by positivity)
  rw [positiveSourceSaturation_cutoff_residual g hL hU hζ x htU htζ]
  change χ t x*e*Q - L*|R| - 4*L*P ≤
    χ t x*e*(deriv (fun s => U s x) t - laplacian (LeviCivita g) g (U t) x) +
      χ t x*e/L*A + V t x*R - 4*ζ t x*e*c
  dsimp only [χ] at *
  simp only [div_eq_mul_inv] at hsm ⊢
  nlinarith only [hmain,hsm,hcut,hgrad]

/-- The actual test is compactly supported whenever the cutoff is; the
unbounded supersolution itself has no support or growth hypothesis. -/
theorem positiveSourceSaturation_cutoff_hasCompactSupport
    {U ζ : M → ℝ} (hζ : HasCompactSupport ζ) (L : ℝ) :
    HasCompactSupport (fun x => (ζ x)^2 * positiveSourceSaturation L (U x)) := by
  simpa only [pow_two] using
    (show HasCompactSupport (fun x => (ζ x*ζ x)*positiveSourceSaturation L (U x)) from
      hζ.mul_right.mul_right)

end RicciFlow.VolumeDichotomy
