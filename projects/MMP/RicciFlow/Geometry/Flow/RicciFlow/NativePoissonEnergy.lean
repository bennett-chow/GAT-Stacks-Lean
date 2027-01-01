/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Elliptic.HarmonicRigidity
import DifferentialGeometry.Geometry.Operator.MetricComparison
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartOpenMass

/-! # Poisson energy in the original volume -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The varying volume cancels the denominator on the right.
The positive energy still includes the actual density. -/
def nativePoissonEnergyContract (q g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M q
  let G := riemannianVolumeDensity q g
  ∀ (D w : C^∞⟮I, M; ℝ⟯) (X : ℝ), (∀ y, ‖w y‖ ≤ X) →
    (∀ y, ΔG g w y = 2 * D y / G y) →
    let H := fun y => G y * g.inner y (gradFun g w y) (gradFun g w y)
    Integrable H μ ∧ (∀ y, 0 ≤ H y) ∧ (∫ y, H y ∂μ) ≤ (∫ y, |2 * D y| ∂μ) * X

open DifferentialGeometry.Integral.DivergenceTheorem

/-- Apply the physical Green identity first. On returning to
the fixed volume, only the source loses the density factor. -/
theorem native_poisson_energy (q g : SmoothRiemannianMetric I M) :
    nativePoissonEnergyContract q g := by
  unfold nativePoissonEnergyContract
  intro μ G D w X hw hΔ F
  let ν := riemannianVolumeMeasure I M g
  let Z := fun y => g.inner y (gradFun g w y) (gradFun g w y)
  have hp : ∀ y, 0 < G y := riemannianVolumeDensity_pos q g
  have hc : Continuous G := (riemannianVolumeDensity_contMDiff q g).continuous
  have hz : Continuous Z :=
    DifferentialGeometry.Analysis.Laplacian.continuous_inner_gradFun_self g w
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  have hi : Integrable F μ := (hc.mul hz).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨hi, fun y => mul_nonneg (hp y).le (metric_inner_self_nonneg g y _), ?_⟩
  have hgreen : (∫ y, Z y ∂ν) = -∫ y, w y * ΔG g w y ∂ν :=
    green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
      (f := fun y => w y) (h := fun y => w y)
      w.contMDiff w.contMDiff (HasCompactSupport.of_compactSpace _)
  have htransfer (f : M → ℝ) : (∫ y, f y ∂ν) = ∫ y, G y * f y ∂μ := by
    have he : ν = μ.withDensity (fun y => ENNReal.ofReal (G y)) :=
      riemannianVolumeMeasure_eq_withDensity q g
    have hm : Measurable (fun y => ENNReal.ofReal (G y)) :=
      ENNReal.measurable_ofReal.comp hc.measurable
    rw [he, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change (ENNReal.ofReal (G y)).toReal • f y = G y * f y
    rw [ENNReal.toReal_ofReal (hp y).le, smul_eq_mul]
  have he (y) : G y * (w y * ΔG g w y) = 2 * D y * w y := by
    rw [hΔ]
    field_simp [(hp y).ne']
  rw [htransfer, htransfer] at hgreen
  simp_rw [he] at hgreen
  have hd : Continuous (fun y => 2 * D y) := continuous_const.mul D.contMDiff.continuous
  change (∫ y, G y * Z y ∂μ) ≤ _
  rw [hgreen, ← integral_neg, ← integral_mul_const]
  refine integral_mono ((hd.mul w.contMDiff.continuous).neg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    ((hd.abs.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_
  intro y
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hw y) (abs_nonneg _)

end DifferentialGeometry.PDE.RicciFlow
end
