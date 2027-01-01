/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineKernelTranslationVelocity
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-! # Two-slice kernel translation along an integral curve of the later signed field -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Calculus
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {d k : ℕ} {M A : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  [IsManifold (𝓡 k) ∞ A] [T2Space A] [SigmaCompactSpace A]
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩

/-- Compact heat commutation on two slices gives the kernel translation
equation on every local trajectory of the later signed gradient. Smoothness
in the later variable is used only for the propagated compact tests. -/
theorem closedLine_kernel_derivative_on_signed_curve
    (g : SmoothRiemannianMetric (𝓡 d) M) (m : SmoothRiemannianMetric (𝓡 k) A)
    (u : A → ℝ) (v : M → ℝ) (hu : ContMDiff (𝓡 k) 𝓘(ℝ) ∞ u)
    (harm : ∀ y, laplacian (LeviCivita m) m u y = 0)
    (γ : ℝ → M) {J : Set ℝ} (hJ : IsOpen J) (hγ : IsMIntegralCurveOn γ (gradientFun g v) J)
    (K : M → A → ℝ) (hk : ContinuousOn (fun z : ℝ × A => K (γ z.1) z.2) (J ×ˢ univ))
    (hs : ∀ r ∈ J, ContMDiff (𝓡 k) 𝓘(ℝ) ∞ (K (γ r)))
    (hd : ContinuousOn (fun z : ℝ × A => mvfderiv (𝓡 k) (K (γ z.1)) z.2 (gradientFun m u z.2))
      (J ×ˢ univ)) :
    let μ := riemannianVolumeMeasure (𝓡 k) A m
    let P (ψ : A → ℝ) (p : M) := ∫ y in tsupport ψ, K p y * ψ y ∂μ
    (∀ ψ : A → ℝ, ContMDiff (𝓡 k) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ → ∀ r ∈ J,
      MDifferentiableAt (𝓡 d) 𝓘(ℝ) (P ψ) (γ r) ∧
      (∫ y in tsupport ψ, K (γ r) y * m.inner y (gradientFun m u y) (gradientFun m ψ y) ∂μ) =
        g.inner (γ r) (gradientFun g v (γ r)) (gradientFun g (P ψ) (γ r))) →
    ∀ r ∈ J, ∀ y, HasDerivAt (fun t => K (γ t) y)
      (-mvfderiv (𝓡 k) (K (γ r)) y (gradientFun m u y)) r := by
  intro μ P hcomm
  apply closedLine_kernel_translation_velocity m u hu harm hJ (fun t => K (γ t)) hk hs hd
  intro ψ hψ hc r hr
  obtain ⟨hP, hD⟩ := hcomm ψ hψ hc r hr
  have hflow := (hγ r hr).hasMFDerivAt (hJ.mem_nhds hr)
  have dh := hasDerivAt_comp_mfderiv_along (𝓡 d) (P ψ) γ r hP hflow.mdifferentiableAt
  apply dh.congr_deriv
  change mvfderiv (𝓡 d) (P ψ) (γ r) (mfderiv 𝓘(ℝ) (𝓡 d) γ r (1 : ℝ)) = _
  rw [hflow.mfderiv]
  change mvfderiv (𝓡 d) (P ψ) (γ r) ((1 : ℝ) • gradientFun g v (γ r)) = _
  rw [one_smul, hD, g.symm _ (gradientFun g v _), inner_gradientFun]

end RicciFlow.VolumeDichotomy
