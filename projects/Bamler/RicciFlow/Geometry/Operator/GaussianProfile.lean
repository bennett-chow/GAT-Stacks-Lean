/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.SmoothProfile
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
/-! # Intrinsic differential identities for the Gaussian profile square

These are the profile term in Bobkov interpolation. They use the actual
Levi-Civita Laplacian and the actual heat equation, with two spatial
derivatives. The full Bobkov inequality is a separate unfinished target.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff

open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
open ProbabilityTheory

/-- The actual intrinsic Laplacian of the Gaussian profile square. -/
theorem laplacian_standardGaussianProfile_sq (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {x : M} (hx : f x ∈ Ioo (0 : ℝ) 1) :
    laplacian (LeviCivita g) g (fun y => standardGaussianProfile (f y) ^ 2) x =
      (-2 * standardGaussianProfile (f x) * gaussianQuantile 0 1 (f x)) *
        laplacian (LeviCivita g) g f x +
      2 * (gaussianQuantile 0 1 (f x) ^ 2 - 1) *
        g.inner x (gradientFun g f x) (gradientFun g f x) := by
  have hphi : ∀ᶠ z in 𝓝 (f x),
      DifferentiableAt ℝ (fun u => standardGaussianProfile u ^ 2) z := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact (hasDerivAt_standardGaussianProfile_sq hz).differentiableAt
  have h := laplacian_comp_of_eventually_differentiable (LeviCivita g) g hphi
    (hasDerivAt_deriv_standardGaussianProfile_sq hx).differentiableAt
    (Eventually.of_forall (hf.mdifferentiable (by norm_num)))
    ((gradientFun_contMDiffAt_one g hf.contMDiffAt).mdifferentiableAt one_ne_zero)
  rw [(hasDerivAt_standardGaussianProfile_sq hx).deriv,
    (hasDerivAt_deriv_standardGaussianProfile_sq hx).deriv] at h
  exact h

/-- The profile-square term of the Bobkov heat operator, for the actual heat equation. -/
theorem heat_standardGaussianProfile_sq (g : SmoothRiemannianMetric I M)
    {u : ℝ → M → ℝ} {t : ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 (u t))
    {x : M} (hx : u t x ∈ Ioo (0 : ℝ) 1)
    (ht : HasDerivAt (fun r => u r x) (laplacian (LeviCivita g) g (u t) x) t) :
    deriv (fun r => standardGaussianProfile (u r x) ^ 2) t -
      laplacian (LeviCivita g) g (fun y => standardGaussianProfile (u t y) ^ 2) x =
      -2 * (gaussianQuantile 0 1 (u t x) ^ 2 - 1) *
        g.inner x (gradientFun g (u t) x) (gradientFun g (u t) x) := by
  have hd := (hasDerivAt_standardGaussianProfile_sq hx).comp t ht
  simp only [Function.comp_def] at hd
  rw [hd.deriv,laplacian_standardGaussianProfile_sq g hu hx]
  ring
end DifferentialGeometry.Geometry.Operator
