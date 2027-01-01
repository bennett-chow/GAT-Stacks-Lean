/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.GaussianAdjoint
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncation
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # The spatial adjoint of the changing Laplacian against one fixed reference volume -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The adjoint on compact spatial tests with respect to the fixed volume of q.
The two density factors implement the two changes of volume. -/
def regularityFixedVolumeAdjoint (q g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : M → ℝ) (x : M) : ℝ :=
  riemannianVolumeDensity q g x *
    laplacian (LeviCivita g) g (fun y => riemannianVolumeDensity g q y * φ y) x

theorem integral_laplacian_eq_fixed_volume_adjoint
    (q g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u φ : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hc : HasCompactSupport φ) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M q
    (∫ x, φ x*laplacian (LeviCivita g) g u x ∂μ) =
      ∫ x, u x*regularityFixedVolumeAdjoint q g φ x ∂μ := by
  intro μ
  let ψ := fun x => riemannianVolumeDensity g q x * φ x
  have hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ := (riemannianVolumeDensity_contMDiff g q).mul hφ
  have hcψ : HasCompactSupport ψ := hc.mul_left
  have hcl : HasCompactSupport (laplacian (LeviCivita g) g ψ) := by
    apply HasCompactSupport.intro hcψ
    intro x hx
    exact (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (notMem_tsupport_iff_eventuallyEq.mp hx)).1
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hi : Integrable (fun x => ψ x * laplacian (LeviCivita g) g u x) ν :=
    Continuous.integrable_of_hasCompactSupport
      (hψ.continuous.mul (contMDiff_laplacian_leviCivita g hu).continuous) hcψ.mul_right
  have hj : Integrable (fun x => u x * laplacian (LeviCivita g) g ψ x) ν :=
    Continuous.integrable_of_hasCompactSupport
      (hu.continuous.mul (contMDiff_laplacian_leviCivita g hψ).continuous) hcl.mul_left
  have green := green_second_identity_of_hasCompactSupport g hψ hu (Or.inl hcψ)
  have hz : (∫ x, ψ x*laplacian (LeviCivita g) g u x -
      u x*laplacian (LeviCivita g) g ψ x ∂ν) = 0 := by
    simpa only [laplacian_levi_eq g hu,laplacian_levi_eq g hψ] using green
  rw [integral_sub hi hj,sub_eq_zero] at hz
  calc
    _ = ∫ x, ψ x*laplacian (LeviCivita g) g u x ∂ν := by
      rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g q]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp only [ψ,smul_eq_mul]; ring
    _ = ∫ x, u x*laplacian (LeviCivita g) g ψ x ∂ν := hz
    _ = _ := by
      rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp only [ψ,regularityFixedVolumeAdjoint,smul_eq_mul]; ring

/-- Spatial integration by parts at an individual time for the saturated
heat equation. It applies also on the retained time set. -/
theorem integral_saturated_time_derivative_eq_fixed_adjoint
    (q g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : ℝ → M → ℝ} {t : ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t))
    (hheat : ∀ x, HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {m : ℝ} (hm : 0 < m) :
    let v := fun s x => regularityValueTruncation m (u s x)
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M q
    (∫ x, φ x*deriv (fun s => v s x) t ∂μ) =
      (∫ x, v t x*regularityFixedVolumeAdjoint q g φ x ∂μ) -
      ∫ x, regularityValueTruncationSecond m (u t x)*(normGradSqFun g (u t) x*φ x) ∂μ := by
  intro v μ
  have hv := (regularityValueTruncation_spatial hu hm).1
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have h1 : Integrable (fun x => φ x * laplacian (LeviCivita g) g (v t) x) μ :=
    Continuous.integrable_of_hasCompactSupport
      (hφ.continuous.mul (contMDiff_laplacian_leviCivita g hv).continuous) hc.mul_right
  have he : Continuous (normGradSqFun g (u t)) := normGradSqFun_continuous g hu
  have h2 : Integrable (fun x => regularityValueTruncationSecond m (u t x) *
      (normGradSqFun g (u t) x * φ x)) μ :=
    (((regularityValueTruncationSecond_continuous m).comp hu.continuous).mul
    (he.mul hφ.continuous)).integrable_of_hasCompactSupport (μ := μ) (hc.mul_left.mul_left)
  rw [← integral_laplacian_eq_fixed_volume_adjoint q g hv hφ hc]
  rw [← integral_sub h1 h2]
  apply integral_congr_ae
  apply ae_of_all _
  intro x
  have h := regularityValueTruncation_heat_residual g hu hheat
    (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := t)) hm x
  rw [derivWithin_univ] at h
  dsimp only [v]
  linear_combination φ x*h

end RicciFlow.VolumeDichotomy
