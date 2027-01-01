/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.PotentialGradient

/-! # Actual gradient-square evolution with a scalar potential -/
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual gradient square is a subsolution with a uniform forcing
controlled by the amplitude squared. This preliminary inequality applies to
signed solutions and has no positivity or reciprocal-density premise. -/
theorem potential_gradient_norm_evolution_le
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) (q : M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (Function.uncurry u) (U ×ˢ univ))
    (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t)) (hq : MDifferentiable I 𝓘(ℝ, ℝ) q)
    (x : M) (Q : Tensor0SSpace 2 I x)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w) (-2 * Q (vec2 v w)) t)
    (heq : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (metricCov (g t)) (g t) (u t) y - q y * u t y) t)
    {κ Q₀ G A : ℝ} (hG : 0 ≤ G) (hA : |u t x| ≤ A)
    (hcurv : Q (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) -
      metricRicciAt (g t) x
        (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) ≤
      κ * (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
    (hqlower : -Q₀ ≤ q x)
    (hqgrad : (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) q x) ≤ G) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x)) t -
      laplacian (metricCov (g t)) (g t)
        (fun y => (g t).inner y (gradientFun (g t) (u t) y)
          (gradientFun (g t) (u t) y)) x ≤
      (2 * κ + 2 * Q₀ + 1) * (g t).inner x
        (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) + G * A ^ 2 := by
  rw [potential_gradient_norm_evolution hU ht g u q hu hs hq x Q hg heq]
  have hH : 0 ≤ (g t).inner x
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) :=
    metric_inner_self_nonneg (g t) x _
  have hHess := normSq0S_nonneg (g t) x 2
    (hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (u t) hs x)
  have hYoung := metric_inner_self_nonneg (g t) x
    (u t x • gradientFun (g t) q x + gradientFun (g t) (u t) x)
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at hYoung
  rw [(g t).symm x (gradientFun (g t) (u t) x) (gradientFun (g t) q x)] at hYoung
  have hpot := mul_le_mul_of_nonneg_right hqlower hH
  have hsq : (u t x) ^ 2 ≤ A ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (u t x))
      (le_trans (abs_nonneg _) hA)).mpr hA
    simpa only [sq_abs] using hh
  have hforce := mul_le_mul_of_nonneg_left hqgrad (sq_nonneg (u t x))
  have hforceA := mul_le_mul_of_nonneg_left hsq hG
  nlinarith only [hHess, hYoung, hpot, hforce, hforceA, hcurv]

end RicciFlow.Analysis.Parabolic
