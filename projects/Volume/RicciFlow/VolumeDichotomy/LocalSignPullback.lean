/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LocalSignCanonical

/-! # Centered canonical fields in the actual common convergence charts -/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- The actual centered gradient identity survives in every local convergence chart. -/
theorem localSign_pullback_centered_gradient_sq
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s f₀ : ℝ} (hQ : 0 < Q)
    (hs : s < Q) (hf₀ : 0 < f₀)
    (φ : N → M) (hφ : IsLocalDiffeomorph J I ∞ φ) (y : N) :
    normGradSqFun (localPullMetric (localSignScaledMetric hn Q hQ s) φ hφ)
      (localPullPotential (localSignCenteredPotential hn Q f₀ s) φ hφ) y =
      scalarCanonicalPotential hn (s / Q) (φ y) / f₀ - (Q - s) ^ 2 *
        metricScalarAt (localPullMetric (localSignScaledMetric hn Q hQ s) φ hφ) y / (Q * f₀) := by
  change normGradSqFun (localPullMetric (localSignScaledMetric hn Q hQ s) φ hφ)
    ((localSignCenteredPotential hn Q f₀ s : M → ℝ) ∘ φ) y = _
  rw [normGradSqFun_localPull _ φ hφ _ y
    ((localSignCenteredPotential hn Q f₀ s).contMDiff.mdifferentiableAt (by simp)),
    metricScalarAt_localPull]
  exact localSign_centered_gradient_sq hn hQ hs hf₀ (φ y)

variable [SigmaCompactSpace N]

/-- The true Hessian, including its Ricci term, is natural under the chart map. -/
theorem localSign_pullback_centered_hessian
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q)
    (f₀ : ℝ) (φ : N → M) (hφ : IsLocalDiffeomorph J I ∞ φ) (y : N)
    (v w : TangentSpace J y) :
    hessFun (localPullMetric (localSignScaledMetric hn Q hQ s) φ hφ)
      (localPullPotential (localSignCenteredPotential hn Q f₀ s) φ hφ) y v w =
      ((localPullMetric (localSignScaledMetric hn Q hQ s) φ hφ).inner y v w / 2 -
        (Q - s) * ricciTensor (localPullMetric (localSignScaledMetric hn Q hQ s) φ hφ) y v w) /
          Real.sqrt (Q * f₀) := by
  change hessFun (localPullMetric (localSignScaledMetric hn Q hQ s) φ hφ)
    ((localSignCenteredPotential hn Q f₀ s : M → ℝ) ∘ φ) y v w = _
  rw [hessFun_localPull, localPullMetric_inner, ricciTensor_localPullMetric]
  exact localSign_centered_hessian hn hQ hs f₀ (φ y)
    (mfderiv J I φ y v) (mfderiv J I φ y w)

end RicciFlow.VolumeDichotomy
