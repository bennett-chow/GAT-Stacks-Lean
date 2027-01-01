/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.BranchEnergyGradientBounds
import RicciFlow.Geometry.Operator.LocalProfileBounds
import RicciFlow.Analysis.Cutoff.ScaledProfileBounds

/-! # Local radial-weight derivatives on every short exponential branch -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Cutoff
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The actual branch energy is smooth on its full inverse domain. -/
theorem branchEnergy_contMDiffOn
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (p : M)
    (B : ExponentialInverseBranch g hg p) :
    ContMDiffOn I 𝓘(ℝ) ∞ (branchEnergy g B) B.dom := by
  let gp : E →L[ℝ] E →L[ℝ] ℝ := g.inner p
  have hc : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun _ : M => gp) B.dom := contMDiffOn_const
  have hi := (hc.clm_apply B.inv_contMDiffOn).clm_apply B.inv_contMDiffOn
  have hh := (contMDiffOn_const (c := (1 / 2 : ℝ))).mul hi
  exact hh

/-- Profile derivative bounds combine with the actual energy estimates on one
branch. The constants are uniform over branches and their base points. -/
theorem branch_profile_derivative_bounds
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (p : M)
    (B : ExponentialInverseBranch g hg p) (u : TangentSpace I p)
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {D₁ D₂ r H : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hφ₁ : ∀ s, |deriv φ s| ≤ D₁) (hφ₂ : ∀ s, |deriv (deriv φ) s| ≤ D₂)
    (hr : Real.sqrt (g.inner p u u) ≤ r)
    (Y : TangentSpace I (expMapIntrinsic g hg p u))
    (hH : |hessFun g (branchEnergy g B) (expMapIntrinsic g hg p u) Y Y| ≤
      H * g.inner (expMapIntrinsic g hg p u) Y Y) :
    |mvfderiv I (fun y => φ (branchEnergy g B y)) (expMapIntrinsic g hg p u) Y| ≤
      D₁ * r * Real.sqrt (g.inner (expMapIntrinsic g hg p u) Y Y) ∧
    |hessFun g (fun y => φ (branchEnergy g B y)) (expMapIntrinsic g hg p u) Y Y| ≤
      (D₂ * r ^ 2 + D₁ * H) * g.inner (expMapIntrinsic g hg p u) Y Y := by
  have hq : expMapIntrinsic g hg p u ∈ B.dom := by
    rw [show expMapIntrinsic g hg p u =
      B.hom (tangentSpaceModelContinuousLinearEquiv (I := I) p u) from B.hom_eq hu]
    exact B.hom.map_source hu
  apply RicciFlow.Geometry.Operator.local_profile_derivative_bounds g hφ B.hom.open_target
    (branchEnergy_contMDiffOn g hg p B) hq hD₁ hD₂ (hφ₁ _) (hφ₂ _) Y _ hH
  exact (branchEnergy_abs_mvfderiv_le g hg p B u hu Y).trans
    (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _))

end RicciFlow.Geometry.Exponential
