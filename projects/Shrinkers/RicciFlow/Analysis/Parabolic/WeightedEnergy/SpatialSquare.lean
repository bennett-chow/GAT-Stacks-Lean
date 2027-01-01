/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Energy.Caccioppoli
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Exact weighted spatial energy by completing the gradient square -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem gradient_square_identity (g : SmoothRiemannianMetric I M)
    (w u : M → ℝ) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
      g.inner x (gradientFun g (fun y => w y ^ 2 * u y) x) (gradientFun g u x) =
      g.inner x (gradientFun g (fun y => w y * u y) x)
        (gradientFun g (fun y => w y * u y) x) -
        u x ^ 2 * g.inner x (gradientFun g w x) (gradientFun g w x) := by
  have hdw := hw.mdifferentiable (by simp) x
  have hdu := hu.mdifferentiable (by simp) x
  rw [gradientFun_mul (f := fun y => w y ^ 2) (h := u) g (hdw.pow 2) hdu,
    gradientFun_pow g 1 hdw,
    gradientFun_mul g hdw hdu]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [g.symm x (gradientFun g u x) (gradientFun g w x)]
  ring

private theorem green_gradientFun (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    (∫ x, g.inner x (gradientFun g f x) (gradientFun g h x)
      ∂riemannianVolumeMeasure I M g) =
      -∫ x, f x * ΔG g ⟨h, hh⟩ x ∂riemannianVolumeMeasure I M g := by
  exact green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    g hf hh (HasCompactSupport.of_compactSpace h)

/-- The exact spatial square identity retains coefficient one on the weight
error, needed for the sharp Davies exponent. No curvature bound is used. -/
theorem weighted_spatial_square (g : SmoothRiemannianMetric I M)
    (w u : M → ℝ) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    (∫ x, w x ^ 2 * u x * laplacian (LeviCivita g) g u x
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, g.inner x (gradientFun g (fun y => w y * u y) x)
        (gradientFun g (fun y => w y * u y) x) ∂riemannianVolumeMeasure I M g) +
      ∫ x, u x ^ 2 * g.inner x (gradientFun g w x) (gradientFun g w x)
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let wu : SmoothScalar g := ⟨fun x => w x * u x, hw.mul hu⟩
  let ws : SmoothScalar g := ⟨w, hw⟩
  have hD : Integrable (fun x => g.inner x (gradientFun g (fun y => w y * u y) x)
      (gradientFun g (fun y => w y * u y) x)) μ :=
    wu.continuous_inner_grad wu |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hE : Integrable (fun x => u x ^ 2 *
      g.inner x (gradientFun g w x) (gradientFun g w x)) μ :=
    (hu.continuous.pow 2 |>.mul (ws.continuous_inner_grad ws)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgreen := green_gradientFun g (fun x => w x ^ 2 * u x) u ((hw.pow 2).mul hu) hu
  simp_rw [gradient_square_identity g w u hw hu] at hgreen
  rw [integral_sub hD hE] at hgreen
  simp_rw [laplacian_levi_eq g hu]
  dsimp only [μ] at hgreen
  linarith only [hgreen]

end RicciFlow.Analysis.Parabolic
