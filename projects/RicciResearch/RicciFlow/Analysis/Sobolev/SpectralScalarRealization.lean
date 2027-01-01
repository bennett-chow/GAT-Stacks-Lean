/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralSmoothMultiplier
import RicciFlow.Analysis.Sobolev.ShiftedLaplacianEquiv
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.RankZeroRealization
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInjectivity
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarComposition

/-! Realization of scalar functions and their differential operators in the
canonical spectral Sobolev spaces. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- The canonical linear embedding of smooth real functions into a spectral
Sobolev space, using their rank-zero tensor representatives. -/
def smoothScalarToHs (g : SmoothRiemannianMetric I M) (σ : ℝ) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] TensorHs g 0 0 σ where
  toFun u := ccTensorToHs g 0 σ (scalarCc g u)
  map_add' u v := by
    have h : scalarCc g (u + v) = scalarCc g u + scalarCc g v := by
      apply SmoothCcTensor.ext_scalar0
      rw [scalar0_scalarCc, SmoothCcTensor.toSection_add, TensorRSField.scalar0_add,
        scalar0_scalarCc, scalar0_scalarCc]
      rfl
    rw [h, ccTensorToHs_add]
  map_smul' c u := by
    have h : scalarCc g (c • u) = c • scalarCc g u := by
      apply SmoothCcTensor.ext_scalar0
      rw [scalar0_scalarCc, SmoothCcTensor.toSection_smul, TensorRSField.scalar0_smul,
        scalar0_scalarCc]
      rfl
    simp only [RingHom.id_apply, h, ccTensorToHs_smul]

/-- The embedding uses the library's existing spectral coefficients. -/
theorem smoothScalarToHs_apply (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (u : C^∞⟮I, M; ℝ⟯) :
    smoothScalarToHs g σ u = ccTensorToHs g 0 σ (scalarCc g u) := rfl

/-- Smooth functions are dense at each nonnegative Sobolev order. -/
theorem smoothScalarToHs_denseRange (g : SmoothRiemannianMetric I M)
    {σ : ℝ} (hσ : 0 ≤ σ) : DenseRange (smoothScalarToHs g σ) := by
  have hsub : Set.range (ccToHsLin g 0 σ) ⊆ Set.range (smoothScalarToHs g σ) := by
    rintro _ ⟨S, rfl⟩
    let u : C^∞⟮I, M; ℝ⟯ :=
      ⟨TensorRSField.scalar0 S.toSection, TensorRSField.scalar0_smooth S.toSection⟩
    have hS : scalarCc g u = S := SmoothCcTensor.ext_scalar0 (scalar0_scalarCc g u)
    exact ⟨u, by simp only [smoothScalarToHs_apply, hS, ccToHsLin_apply]⟩
  exact Dense.mono hsub (ccToHsLin_dense g 0 hσ)

/-- Equality of embedded smooth functions is actual pointwise equality. -/
theorem smoothScalarToHs_injective (g : SmoothRiemannianMetric I M) (σ : ℝ) :
    Function.Injective (smoothScalarToHs g σ) := by
  intro u v h
  have ht := ccToHs_injective g 0 σ h
  have hf := congrArg (fun S : SmoothCcTensor g 0 0 => TensorRSField.scalar0 S.toSection) ht
  simp only [scalar0_scalarCc] at hf
  ext x
  exact congrFun hf x

/-- Sobolev inclusion preserves the represented smooth function. -/
theorem tensorHsInclusion_smoothScalarToHs (g : SmoothRiemannianMetric I M)
    {τ σ : ℝ} (h : τ ≤ σ) (u : C^∞⟮I, M; ℝ⟯) :
    tensorHsInclusion h (smoothScalarToHs g σ u) = smoothScalarToHs g τ u :=
  tensorHsInclusion_ccTensorToHs g 0 h (scalarCc g u)

/-- Changing the notation for an equal Sobolev order preserves the function. -/
theorem castEquiv_smoothScalarToHs (g : SmoothRiemannianMetric I M)
    {τ σ : ℝ} (h : σ = τ) (u : C^∞⟮I, M; ℝ⟯) :
    TensorHs.castEquiv h (smoothScalarToHs g σ u) = smoothScalarToHs g τ u := by
  subst τ
  rfl

/-- Bounded smooth multiplication represents pointwise multiplication. -/
theorem appHs_smoothScalarToHs (g : SmoothRiemannianMetric I M) (n : ℕ)
    (a u : C^∞⟮I, M; ℝ⟯) :
    appHs g 0 0 n (scalarCc g a) (smoothScalarToHs g (n : ℝ) u) =
      smoothScalarToHs g (n : ℝ) (a * u) := by
  rw [smoothScalarToHs_apply, appHs_apply_ccTensorToHs, app_scalarCc,
    smoothScalarToHs_apply]
  congr 1
  apply SmoothCcTensor.ext_scalar0
  funext x
  rw [scalar0_smul_cc, scalar0_scalarCc, scalar0_scalarCc]
  rfl

/-- The spectral Laplacian agrees with the geometric scalar Laplacian on
smooth functions at every real Sobolev order. -/
theorem tensorScaleLaplacian_smoothScalarToHs (g : SmoothRiemannianMetric I M)
    (σ : ℝ) (u : C^∞⟮I, M; ℝ⟯) :
    tensorScaleLaplacian σ (smoothScalarToHs g (σ + 2) u) =
      smoothScalarToHs g σ ⟨ΔG g u, Δ_g_contMDiff g u⟩ := by
  change tensorScaleLaplacian σ (ccTensorToHs g 0 (σ + 2) (scalarCc g u)) =
    ccTensorToHs g 0 σ (scalarCc g (⟨ΔG g u, Δ_g_contMDiff g u⟩ : C^∞⟮I, M; ℝ⟯))
  rw [tensorScaleLaplacian_apply_ccTensorToHs]
  congr 1
  apply SmoothCcTensor.ext_scalar0
  funext x
  rw [rawLap_cc_scalar]
  have hu : (⟨TensorRSField.scalar0 (scalarCc g u).toSection,
      TensorRSField.scalar0_smooth (scalarCc g u).toSection⟩ : C^∞⟮I, M; ℝ⟯) = u := by
    ext y
    exact congrFun (scalar0_scalarCc g u) y
  exact (congrArg (fun v : C^∞⟮I, M; ℝ⟯ => ΔG g v x) hu).trans
    (congrFun (scalar0_scalarCc g (⟨ΔG g u, Δ_g_contMDiff g u⟩ : C^∞⟮I, M; ℝ⟯)) x).symm

/-- The shifted isomorphism represents `u - Δu`, including its actual scalar
rather than only spectral meaning. -/
theorem tensorOneSubLaplacianEquiv_smoothScalarToHs (g : SmoothRiemannianMetric I M)
    (σ : ℝ) (u : C^∞⟮I, M; ℝ⟯) :
    tensorOneSubLaplacianEquiv g 0 0 σ (smoothScalarToHs g (σ + 2) u) =
      smoothScalarToHs g σ (u - ⟨ΔG g u, Δ_g_contMDiff g u⟩) := by
  change (tensorOneSubLaplacianEquiv g 0 0 σ).toContinuousLinearEquiv.toContinuousLinearMap _ = _
  rw [tensorOneSubLaplacianEquiv_toContinuousLinearMap, sub_apply,
    tensorHsInclusion_smoothScalarToHs, tensorScaleLaplacian_smoothScalarToHs]
  exact ((smoothScalarToHs g σ).map_sub u _).symm

end RicciFlow.Analysis
