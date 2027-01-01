/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.InformationInequality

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

/-- The full gradient-square evolution for an actual positive or signed
solution of the heat equation with potential. The scalar potential and its
spatial derivative are retained, together with the negative Hessian term. -/
theorem potential_gradient_norm_evolution
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) (q : M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (Function.uncurry u) (U ×ˢ univ))
    (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t)) (hq : MDifferentiable I 𝓘(ℝ, ℝ) q)
    (x : M) (Q : Tensor0SSpace 2 I x)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w) (-2 * Q (vec2 v w)) t)
    (heq : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (metricCov (g t)) (g t) (u t) y - q y * u t y) t) :
    deriv (fun r => (g r).inner x (gradientFun (g r) (u r) x)
      (gradientFun (g r) (u r) x)) t -
      laplacian (metricCov (g t)) (g t)
        (fun y => (g t).inner y (gradientFun (g t) (u t) y)
          (gradientFun (g t) (u t) y)) x =
      -2 * normSq0S (g t) x 2 (hessianSec (metricCov (g t))
        (metricCov_smooth (g t)) (u t) hs x) +
      2 * (Q (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) -
        metricRicciAt (g t) x
          (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))) -
      2 * q x * (g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) -
      2 * u t x * (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) (u t) x) := by
  let F : M → ℝ := fun y => laplacian (metricCov (g t)) (g t) (u t) y - q y * u t y
  have htime : (fun y => deriv (fun r => u r y) t) = F :=
    funext fun y => (heq y).deriv
  have hdf (v : TangentSpace I x) : HasDerivAt (fun r => mvfderiv (I := I) (u r) x v)
      (mvfderiv (I := I) F x v) t := by
    simpa only [htime] using hasDerivAt_mvfderiv_time_of_contMDiffOn
      hU ht hu (BoundarylessManifold.isInteriorPoint (I := I)) v
  have hevol := (normGradSq_time g u F Q hg hdf).deriv
  change deriv (fun r => (g r).inner x (gradientFun (g r) (u r) x)
    (gradientFun (g r) (u r) x)) t =
    2 * Q (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) +
      2 * (g t).inner x (gradientFun (g t) F x) (gradientFun (g t) (u t) x) at hevol
  have hF : gradientFun (g t) F x =
      gradientFun (g t) (fun y => laplacian (metricCov (g t)) (g t) (u t) y) x -
      (q x • gradientFun (g t) (u t) x + u t x • gradientFun (g t) q x) := by
    have hlap : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (laplacian (metricCov (g t)) (g t) (u t)) :=
      contMDiff_laplacian_leviCivita (g t) hs
    have hh := gradientFun_sub (g t)
      (f := fun y => laplacian (metricCov (g t)) (g t) (u t) y)
      (h := fun y => q y * u t y)
      (hlap.mdifferentiable (by simp) x) ((hq x).mul (hs.mdifferentiable (by simp) x))
    rw [gradientFun_mul (g t) (hq x) (hs.mdifferentiable (by simp) x)] at hh
    exact hh
  rw [hevol, hF, laplacian_gradient_norm_sq_eq (g t) hs x]
  simp only [map_sub, sub_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [(g t).symm x
    (gradientFun (g t) (fun y => laplacian (metricCov (g t)) (g t) (u t) y) x)
    (gradientFun (g t) (u t) x)]
  ring

end RicciFlow.Analysis.Parabolic
