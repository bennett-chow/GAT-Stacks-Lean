/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitHessian

/-! # The Ricci component along the actual centered gradient -/
noncomputable section
open Bundle Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The soliton differential-scalar identity controls the Ricci component of
our actual centered gradient by a small scalar-gradient coefficient. -/
theorem localSign_centered_Ricci_identity
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q)
    (f₀ : ℝ) (x : M) (v : TangentSpace I x) :
    ricciTensor (localSignScaledMetric hn Q hQ s) x
      (gradFun (localSignScaledMetric hn Q hQ s)
        (localSignCenteredPotential hn Q f₀ s) x) v =
      (Q-s) / (2 * Real.sqrt (Q*f₀)) *
        mvfderiv I (fun y => metricScalarAt (localSignScaledMetric hn Q hQ s) y) x v := by
  let P := canonicalPotential g f 1 hn.1 hn.2.1 (s/Q)
  let G := localSignScaledMetric hn Q hQ s
  have hsol := gradientRicciSoliton_scaleMetric
    (canonicalMetricFamily_gradientRicciSoliton g f 1 hn.1 hn.2.1
      (localSign_time_mem hQ hs)) Q hQ
  have hd := gradientRicciSoliton_differential_scalar hsol x v
  have hP := P.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hmul : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => (Q-s) / Real.sqrt (Q*f₀) * P y) x :=
    mdifferentiableAt_const.mul hP
  have hg : gradFun G (localSignCenteredPotential hn Q f₀ s) x =
      ((Q-s) / Real.sqrt (Q*f₀)) • gradFun G P x := by
    simp only [← gradient_eq_gradFun]
    change gradientFun G (fun y => (Q-s) / Real.sqrt (Q*f₀) * P y +
      ((Module.finrank ℝ E : ℝ)*s/2-Q*f₀) / Real.sqrt (Q*f₀)) x = _
    rw [gradientFun_add G hmul mdifferentiableAt_const, gradientFun_const, add_zero]
    exact gradientFun_const_smul G _ hP
  change ricciTensor G x (gradFun G (localSignCenteredPotential hn Q f₀ s) x) v = _
  rw [hg, map_smul, smul_apply, smul_eq_mul]
  change mvfderiv I (fun y => metricScalarAt G y) x v =
    2 * ricciTensor G x (gradFun G P x) v at hd
  rw [hd]
  ring

end RicciFlow.VolumeDichotomy
