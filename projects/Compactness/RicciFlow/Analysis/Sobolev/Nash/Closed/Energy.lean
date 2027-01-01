/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.SpectralIdentification
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Energy

/-! # The closed scalar spectral energy is the actual gradient integral -/
noncomputable section
open DifferentialGeometry MeasureTheory Manifold
open scoped Manifold ContDiff ENNReal RealInnerProductSpace InnerProductSpace BigOperators
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Parseval and the actual smooth Laplacian identify the summable spectral energy
with the original gradient integral, rather than postulating that identification. -/
theorem hasSum_closed_spectral_gradient_energy (g : SmoothRiemannianMetric I M)
    (u : SmoothScalar g) :
    HasSum (fun i : EigenIdx g => laplacianEigenvalueOf i.1.val *
      ⟪resolventHilbertEigenbasisSigma g i, smoothToLp g u⟫_ℝ ^ 2)
      (∫ x, normGradSqFun g u.toFun x ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
  let b := resolventHilbertEigenbasisSigma g
  let v := smoothToLp g u
  let w := smoothToLp g u.laplacian
  have hc (i : EigenIdx g) : ⟪b i, w⟫_ℝ = -laplacianEigenvalueOf i.1.val * ⟪b i, v⟫_ℝ := by
    have h := laplacianOp_inner_eigenbasis g
      ⟨smoothToH1Compl g u, smoothToH1Compl_mem_laplacianDomain u⟩ i
    rw [laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian,
      H1ComplToLp_smoothToH1Compl] at h
    exact h
  have hs := b.hasSum_inner_mul_inner v (-w)
  have heq : (fun i => ⟪v, b i⟫_ℝ * ⟪b i, -w⟫_ℝ) =
      (fun i => laplacianEigenvalueOf i.1.val * ⟪b i, v⟫_ℝ ^ 2) := by
    funext i
    rw [inner_neg_right, hc, real_inner_comm v (b i)]
    ring
  rw [heq] at hs
  have hid : ⟪v, -w⟫_ℝ =
      ∫ x, normGradSqFun g u.toFun x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
    rw [inner_neg_right, smoothToLp_inner_eq_integral_mul,
      integral_normGradSqFun_eq_integral_neg_laplacian_mul g u.smooth
        (HasCompactSupport.of_compactSpace u.toFun), ← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change -(u.toFun x * u.laplacian.toFun x) =
        -laplacian (LeviCivita g) g u.toFun x * u.toFun x
      have he := laplacian_levi_eq g u.smooth x
      change laplacian (LeviCivita g) g u.toFun x = u.laplacian.toFun x at he
      rw [he]
      ring
  rwa [hid] at hs
end RicciFlow.Analysis.Sobolev
