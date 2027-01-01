/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.CompactLeftGreen
import RicciFlow.Analysis.Sobolev.GradientEnergyContinuity
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Local spatial energy with compactly supported smooth cutoffs -/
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
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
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

/-- The exact spatial square identity retains coefficient one on the weight
error, needed for the sharp Davies exponent. Only the weight is compactly
supported; the solution and ambient manifold may be unbounded. -/
theorem weighted_spatial_square_of_compactSupport (g : SmoothRiemannianMetric I M)
    (w u : M → ℝ) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hwc : HasCompactSupport w) :
    (∫ x, w x ^ 2 * u x * laplacian (LeviCivita g) g u x
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, g.inner x (gradientFun g (fun y => w y * u y) x)
        (gradientFun g (fun y => w y * u y) x) ∂riemannianVolumeMeasure I M g) +
      ∫ x, u x ^ 2 * g.inner x (gradientFun g w x) (gradientFun g w x)
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  have hD : Integrable (fun x => g.inner x (gradientFun g (fun y => w y * u y) x)
      (gradientFun g (fun y => w y * u y) x)) μ := by
    simpa only [one_mul] using
      Sobolev.integrable_weighted_gradient_energy_of_smooth_compactSupport g
        (v := fun x => w x * u x) (hw.mul hu) hwc.mul_right (continuous_const (y := (1 : ℝ)))
  have hE : Integrable (fun x => u x ^ 2 *
      g.inner x (gradientFun g w x) (gradientFun g w x)) μ :=
    Sobolev.integrable_weighted_gradient_energy_of_smooth_compactSupport g hw hwc
      (hu.continuous.pow 2)
  have hw2 : HasCompactSupport (fun x => w x ^ 2) :=
    hwc.comp_left (g := fun z : ℝ => z ^ 2) (by simp)
  have htest : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => w x ^ 2 * u x) := (hw.pow 2).mul hu
  have htestc : HasCompactSupport (fun x => w x ^ 2 * u x) := hw2.mul_right
  have hgreen := Integration.ByParts.integral_gradient_pairing_eq_neg_laplacian_of_compact_left
    (I := I) (M := M) g htest hu htestc
  simp_rw [gradient_square_identity g w u hw hu] at hgreen
  rw [integral_sub hD hE] at hgreen
  change (∫ x, g.inner x (gradientFun g (fun y => w y * u y) x)
      (gradientFun g (fun y => w y * u y) x) ∂μ) -
      (∫ x, u x ^ 2 * g.inner x (gradientFun g w x) (gradientFun g w x) ∂μ) =
      -(∫ x, w x ^ 2 * u x * laplacian (LeviCivita g) g u x ∂μ) at hgreen
  linarith only [hgreen]

end RicciFlow.Analysis.Parabolic
