/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralScalarRealization
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.ContinuousMultiplier
import DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.SpectralIdentification

/-! The actual L2 realization and weighted integration on scalar Sobolev spaces. -/

noncomputable section
open MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical realization of a nonnegative scalar Sobolev order in L2. -/
def scalarHsToLp (g : SmoothRiemannianMetric I M) {σ : ℝ} (hσ : 0 ≤ σ) :
    TensorHs g 0 0 σ →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (scalarH0EquivLp g).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (tensorHsInclusion hσ)

/-- The realization is faithful. -/
theorem scalarHsToLp_injective (g : SmoothRiemannianMetric I M)
    {σ : ℝ} (hσ : 0 ≤ σ) : Function.Injective (scalarHsToLp g hσ) :=
  (scalarH0EquivLp g).injective.comp (tensorHsInclusion_injective hσ)

/-- Smooth functions are sent to their actual volume-measure L2 classes. -/
theorem scalarHsToLp_smoothScalarToHs (g : SmoothRiemannianMetric I M)
    {σ : ℝ} (hσ : 0 ≤ σ) (u : C^∞⟮I, M; ℝ⟯) :
    scalarHsToLp g hσ (smoothScalarToHs g σ u) = smoothToLp g ⟨u, u.contMDiff⟩ := by
  change scalarH0EquivLp g (tensorHsInclusion hσ (smoothScalarToHs g σ u)) = _
  rw [tensorHsInclusion_smoothScalarToHs, smoothScalarToHs_apply]
  apply Lp.ext
  have h := scalarH0EquivLp_ccTensorToHs g (scalarCc g u)
  rw [scalar0_scalarCc] at h
  exact h.trans (MemLp.coeFn_toLp (SmoothScalar.memLp_two (⟨u, u.contMDiff⟩ : SmoothScalar g))).symm

/-- The L2 realization is unchanged by Sobolev inclusion. -/
theorem scalarHsToLp_inclusion (g : SmoothRiemannianMetric I M)
    {τ σ : ℝ} (hτ : 0 ≤ τ) (hτσ : τ ≤ σ) (u : TensorHs g 0 0 σ) :
    scalarHsToLp g hτ (tensorHsInclusion hτσ u) = scalarHsToLp g (hτ.trans hτσ) u := by
  change scalarH0EquivLp g (tensorHsInclusion hτ (tensorHsInclusion hτσ u)) =
    scalarH0EquivLp g (tensorHsInclusion (hτ.trans hτσ) u)
  rw [tensorHsInclusion_trans_apply hτ hτσ]

/-- Integration against a smooth density as a bounded functional on a
nonnegative Sobolev space. -/
def scalarHsMean (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯)
    {σ : ℝ} (hσ : 0 ≤ σ) : TensorHs g 0 0 σ →L[ℝ] ℝ :=
  (innerSL ℝ (smoothToLp g ⟨ρ, ρ.contMDiff⟩)).comp (scalarHsToLp g hσ)

/-- On smooth functions the functional is the ordinary weighted integral. -/
theorem scalarHsMean_smoothScalarToHs (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) {σ : ℝ} (hσ : 0 ≤ σ) (u : C^∞⟮I, M; ℝ⟯) :
    scalarHsMean g ρ hσ (smoothScalarToHs g σ u) =
      ∫ x, ρ x * u x ∂riemannianVolumeMeasure I M g := by
  change ⟪smoothToLp g ⟨ρ, ρ.contMDiff⟩, scalarHsToLp g hσ (smoothScalarToHs g σ u)⟫_ℝ = _
  rw [scalarHsToLp_smoothScalarToHs]
  exact smoothToLp_inner_eq_integral_mul g ⟨ρ, ρ.contMDiff⟩ ⟨u, u.contMDiff⟩

/-- Weighted integration is compatible with the canonical Sobolev inclusions. -/
theorem scalarHsMean_inclusion (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) {τ σ : ℝ} (hτ : 0 ≤ τ) (hτσ : τ ≤ σ)
    (u : TensorHs g 0 0 σ) :
    scalarHsMean g ρ hτ (tensorHsInclusion hτσ u) = scalarHsMean g ρ (hτ.trans hτσ) u := by
  change ⟪smoothToLp g ⟨ρ, ρ.contMDiff⟩, scalarHsToLp g hτ (tensorHsInclusion hτσ u)⟫_ℝ = _
  rw [scalarHsToLp_inclusion]
  rfl

/-- The spectral realization reproduces the actual volume integral pairing. -/
theorem scalarHsToLp_inner_smooth (g : SmoothRiemannianMetric I M)
    {σ : ℝ} (hσ : 0 ≤ σ) (u v : C^∞⟮I, M; ℝ⟯) :
    ⟪scalarHsToLp g hσ (smoothScalarToHs g σ u),
      scalarHsToLp g hσ (smoothScalarToHs g σ v)⟫_ℝ =
      ∫ x, u x * v x ∂riemannianVolumeMeasure I M g := by
  rw [scalarHsToLp_smoothScalarToHs, scalarHsToLp_smoothScalarToHs]
  exact smoothToLp_inner_eq_integral_mul g ⟨u, u.contMDiff⟩ ⟨v, v.contMDiff⟩

/-- The existing H1 norm controls the L2 realization of each smooth function. -/
theorem norm_scalarHsToLp_smooth_le_H1 (g : SmoothRiemannianMetric I M)
    {σ : ℝ} (hσ : 0 ≤ σ) (u : C^∞⟮I, M; ℝ⟯) :
    ‖scalarHsToLp g hσ (smoothScalarToHs g σ u)‖ ≤
      ‖smoothToH1Compl g (⟨u, u.contMDiff⟩ : SmoothScalar g)‖ := by
  rw [scalarHsToLp_smoothScalarToHs, ← H1ComplToLp_smoothToH1Compl]
  exact norm_H1ComplToLp_apply_le g _

end RicciFlow.Analysis
