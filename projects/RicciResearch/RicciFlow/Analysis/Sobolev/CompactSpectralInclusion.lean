/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower

/-! Compactness of the canonical spectral Sobolev inclusion with a loss of
 two derivatives. The proof conjugates the actual compact resolvent by the
 isometries that rescale its spectral coefficients. -/

noncomputable section

open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff RealInnerProductSpace

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private def spectralRescaling (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ) :
    TensorHs g r s σ ≃ₗᵢ[ℝ] TensorL2 r s g :=
  TensorHs.rescaleEquivL2.trans
    (tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g r s)).repr.symm

private theorem spectralRescaling_coeff (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (σ : ℝ) (u : TensorHs g r s σ) (i : TensorEigenIdx g r s) :
    tensorL2Coeff (tensorResolventL2_isCompactOperator g r s)
      (spectralRescaling g r s σ u) i = Real.sqrt (tensorSobolevWeight i σ) * u.coeff i := by
  unfold spectralRescaling tensorL2Coeff
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem sqrt_weight_add_two (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (σ : ℝ) (i : TensorEigenIdx g r s) :
    Real.sqrt (tensorSobolevWeight i (σ + 2)) =
      (1 + TensorEigenIdx.lambda i) * Real.sqrt (tensorSobolevWeight i σ) := by
  rw [TensorHs.tensorSobolevWeight_add, Real.sqrt_mul (tensorSobolevWeight_nonneg i σ)]
  simp only [tensorSobolevWeight, Real.rpow_two, Real.sqrt_sq_eq_abs]
  rw [abs_of_nonneg (le_trans zero_le_one (one_le_one_add_lambda i))]
  ring

/-- The canonical inclusion from spectral order `σ + 2` to order `σ` is
compact, at every real order and in every tensor rank. -/
theorem tensorHsInclusion_add_two_isCompactOperator (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (σ : ℝ) :
    IsCompactOperator
      (tensorHsInclusion (g := g) (r := r) (s := s) (show σ ≤ σ + 2 by linarith)) := by
  let hc := tensorResolventL2_isCompactOperator g r s
  let e := spectralRescaling g r s σ
  let f := spectralRescaling g r s (σ + 2)
  have hcoeff (u : TensorHs g r s (σ + 2)) (i : TensorEigenIdx g r s) :
      tensorL2Coeff hc (tensorResolventL2 g r s (f u)) i =
        i.1.val * tensorL2Coeff hc (f u) i := by
    rw [tensorL2Coeff_eq_inner, ← tensorResolventL2_symm,
      tensorResolventHilbertEigenbasisSigma_ofCompact_isEigenvector,
      real_inner_smul_left, ← tensorL2Coeff_eq_inner]
  have heq : tensorHsInclusion (g := g) (r := r) (s := s)
      (show σ ≤ σ + 2 by linarith) =
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((tensorResolventL2 g r s).comp f.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext u : 1
    apply e.injective
    change e _ = e (e.symm (tensorResolventL2 g r s (f u)))
    rw [e.apply_symm_apply]
    apply (tensorResolventHilbertEigenbasisSigma hc).repr.injective
    ext i
    change tensorL2Coeff hc (e _) i = tensorL2Coeff hc (tensorResolventL2 g r s (f u)) i
    rw [hcoeff]
    change tensorL2Coeff hc (spectralRescaling g r s σ _) i =
      i.1.val * tensorL2Coeff hc (spectralRescaling g r s (σ + 2) u) i
    rw [spectralRescaling_coeff, spectralRescaling_coeff,
      tensorHsInclusion_coeff_apply, sqrt_weight_add_two]
    have hμ : i.1.val * (1 + TensorEigenIdx.lambda i) = 1 := by
      unfold TensorEigenIdx.lambda tensorLaplacianEigenvalueOf
      field_simp [i.1.val_ne_zero]
      ring
    calc
      _ = (i.1.val * (1 + TensorEigenIdx.lambda i)) *
          (Real.sqrt (tensorSobolevWeight i σ) * u.coeff i) := by rw [hμ, one_mul]
      _ = _ := by ring
  rw [heq]
  exact (hc.comp_clm f.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap

end RicciFlow.Analysis
