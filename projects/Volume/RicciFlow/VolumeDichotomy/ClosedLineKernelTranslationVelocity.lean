/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineKernelVelocityByParts
import RicciFlow.VolumeDichotomy.ClosedLineTrajectoryKernelDerivative

/-! # The later-pole velocity of the physical kernel from compact heat tests -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Along a later-pole trajectory, compact-test commutation and earlier kernel
regularity determine the pointwise derivative at every earlier regular point.
The two derivatives have opposite signs. -/
theorem closedLine_kernel_translation_velocity (g : SmoothRiemannianMetric (𝓡 d) M)
    (u : M → ℝ) (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u)
    (harm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {J : Set ℝ} (hJ : IsOpen J) (K : ℝ → M → ℝ)
    (hk : ContinuousOn (uncurry K) (J ×ˢ univ))
    (hs : ∀ r ∈ J, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (K r))
    (hd : ContinuousOn (fun z : ℝ × M => mvfderiv (𝓡 d) (K z.1) z.2 (gradientFun g u z.2))
      (J ×ˢ univ)) :
    let μ := riemannianVolumeMeasure (𝓡 d) M g
    (∀ ψ : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ → ∀ r ∈ J,
      HasDerivAt (fun t => ∫ x in tsupport ψ, K t x * ψ x ∂μ)
        (∫ x in tsupport ψ, K r x * g.inner x (gradientFun g u x) (gradientFun g ψ x) ∂μ) r) →
    ∀ r ∈ J, ∀ x, HasDerivAt (fun t => K t x) (-mvfderiv (𝓡 d) (K r) x (gradientFun g u x)) r := by
  intro μ commute
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  intro r hr x
  refine closedLine_kernel_derivative_of_tests (d := d) μ hJ K
    (fun q y => -mvfderiv (𝓡 d) (K q) y (gradientFun g u y)) hk hd.neg ?_ hr x
  intro ψ hψ hc q hq
  have eqn (t : ℝ) : (∫ x in tsupport ψ, K t x * ψ x ∂μ) = ∫ x, ψ x * K t x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have vel := commute ψ hψ hc q hq
  simp_rw [eqn] at vel
  rw [closedLine_kernel_test_of_harmonic_direction g u (K q) ψ hu (hs q hq) hψ hc harm] at vel
  exact vel

end RicciFlow.VolumeDichotomy
