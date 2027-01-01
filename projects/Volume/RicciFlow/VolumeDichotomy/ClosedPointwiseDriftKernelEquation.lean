/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompactDriftKernelAdjoint
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # From compact heat tests to pointwise infinitesimal shrinker symmetry -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration.ByParts
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a shrinking slice the compact-test commutator determines the pointwise
transport law. Here A is the later-pole transport derivative including its age,
and T is the ordinary earlier-time derivative from the conjugate heat equation. -/
theorem closedTangent_pointwise_kernel_scaling_of_compact_tests
    (g : SmoothRiemannianMetric (𝓡 d) M) (f K A T : M → ℝ) (τ n : ℝ)
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f) (hK : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ K)
    (hA : Continuous A) :
    let μ := riemannianVolumeMeasure (𝓡 d) M g
    let L := laplacian (LeviCivita g) g
    let D (u : M → ℝ) (x : M) := g.inner x (gradientFun g u x) (gradientFun g f x)
    (∀ x, τ * (metricScalarAt g x + L f x) = n/2) →
    (∀ x, T x = -L K x + metricScalarAt g x * K x) →
    (∀ φ : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      (∫ x, φ x * A x ∂μ) = τ * ∫ x, K x * (L φ x - D φ x) ∂μ) →
    ∀ x, A x + τ * (T x - D K x) = n/2 * K x := by
  intro μ L D trace heat weak
  let U x := L K x + D K x + K x * L f x
  have cU : Continuous U := ((contMDiff_laplacian_leviCivita g hK).continuous.add
    (WithBoundary.continuous_g_inner_gradFun_gradFun g hK hf)).add
      (hK.continuous.mul (contMDiff_laplacian_leviCivita g hf).continuous)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have cont : Continuous (fun x => A x - τ * U x) := hA.sub (continuous_const.mul cU)
  have hz : (fun x => A x - τ * U x) =ᵐ[μ] 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 d) cont.locallyIntegrable
    intro φ smooth compact
    have one : Integrable (fun x => φ x * A x) μ :=
      (smooth.continuous.mul hA).integrable_of_hasCompactSupport (μ := μ)
        compact.mul_right
    have two : Integrable (fun x => φ x * U x) μ :=
      (smooth.continuous.mul cU).integrable_of_hasCompactSupport (μ := μ)
        compact.mul_right
    have scaled : Integrable (fun x => τ * (φ x * U x)) μ := two.const_mul τ
    have adj := closedTangent_compact_drift_kernel_adjoint g f K φ hf hK smooth compact
    have eq := weak φ smooth compact
    rw [adj] at eq
    change (∫ x, φ x * (A x - τ * U x) ∂μ) = 0
    simp_rw [mul_sub,mul_left_comm (φ _) τ]
    rw [integral_sub one scaled,integral_const_mul,sub_eq_zero]
    exact eq
  intro x
  have eq : A x - τ * U x = 0 := congrFun (Measure.eq_of_ae_eq hz cont continuous_const) x
  dsimp only [U] at eq
  rw [heat x]
  linear_combination eq + K x * trace x

end RicciFlow.VolumeDichotomy
