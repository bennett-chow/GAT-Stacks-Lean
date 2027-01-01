/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.MixedHarmonicBochner
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.ShiftedRicciSchwarz

/-! Mixed harmonic Laplacian forcing under a Ricci lower bound only. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The original mixed-gradient Laplacian is bounded by Hessian products,
positive shifted-Ricci diagonal products and the vanishing metric error.
Only a Ricci LOWER bound on the open harmonic domain is required. -/
theorem abs_laplacian_inner_gradFun_le_of_local_ricci_lower_bound
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hfh : ∀ y ∈ U, laplacian (LeviCivita g) g f y = 0)
    (hhh : ∀ y ∈ U, laplacian (LeviCivita g) g h y = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ))
    {x : M} (hx : x ∈ U) :
    let Ef := normGradSqFun g f x
    let Eh := normGradSqFun g h x
    let Qf := ricciTensor g x (gradFun g f x) (gradFun g f x) + κ * Ef
    let Qh := ricciTensor g x (gradFun g h x) (gradFun g h x) + κ * Eh
    |laplacian (LeviCivita g) g (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x| ≤
      2 * (Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
        Real.sqrt (normSq0S g x 2 (hessTensorAt g h x))) +
      2 * (Real.sqrt Qf * Real.sqrt Qh) +
      2 * κ * (Real.sqrt Ef * Real.sqrt Eh) := by
  dsimp only
  rw [laplacian_inner_gradFun_eq_of_contMDiffOn_harmonic g hU hf hh hfh hhh hx]
  have hH := abs_inner0S_le g x 2 (hessTensorAt g f x) (hessTensorAt g h x)
  have hR := abs_ricci_pairing_le_shifted_diagonal_sqrts g x hκ (hRic x hx)
    (gradFun g f x) (gradFun g h x)
  have ht := abs_add_le (2 * inner0S g x 2 (hessTensorAt g f x) (hessTensorAt g h x))
    (2 * ricciTensor g x (gradFun g f x) (gradFun g h x))
  simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at ht
  change |ricciTensor g x (gradFun g f x) (gradFun g h x)| ≤
    Real.sqrt (ricciTensor g x (gradFun g f x) (gradFun g f x) + κ * normGradSqFun g f x) *
      Real.sqrt (ricciTensor g x (gradFun g h x) (gradFun g h x) + κ * normGradSqFun g h x) +
    κ * (Real.sqrt (normGradSqFun g f x) * Real.sqrt (normGradSqFun g h x)) at hR
  linarith
end DifferentialGeometry
