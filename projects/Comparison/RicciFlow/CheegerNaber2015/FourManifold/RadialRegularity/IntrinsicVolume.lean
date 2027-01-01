import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.Native
import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral

/-! The Euclidean density in the radial equation gives the intrinsic Riemannian measure
of the smooth limit metric on the parameter disk. -/
noncomputable section
open Manifold Metric Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Integral.Measure DifferentialGeometry.Geometry Tensor.Coordinates
variable {n : ℕ} {s r : ℝ} {G : C(coordinateBall n r, MetricCoefficients n)}
  {hsr : s ≤ r} {g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)}
local notation "Ec" => Coordinates n
private local instance : MeasurableSpace (Coordinates n) := borel _
private local instance : BorelSpace (Coordinates n) := ⟨rfl⟩
private local instance : MeasurableSpace (coordinateBall n s) := borel _
private local instance : BorelSpace (coordinateBall n s) := ⟨rfl⟩

private theorem density_factor (hg : IsCoefficientMetric G hsr g) (p z : coordinateBall n s) :
    (Measure.addHaarScalarFactor (modelHaar (E := Ec)) volume : ℝ) * chartDensity g p z =
      limitVolumeDensity G z := by
  let w : coordinateBall n r := ⟨z,ball_subset_ball hsr z.property⟩
  let B : LinearMap.BilinForm ℝ Ec := (G w).toBilinForm
  have he := modelHaarScalarFactor_mul_sqrt_det_toMatrix B (EuclideanSpace.basisFun (Fin n) ℝ)
  have hm : LinearMap.BilinForm.toMatrix (chartModelBasis Ec) B = chartGramMatrix g p z := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, chartGramMatrix_apply,
      chartBasisVecFiber_coordinateBall, chartBasisVecFiber_coordinateBall]
    exact (hg z _ _).symm
  have ho : LinearMap.BilinForm.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis B =
      Matrix.of (fun i j : Fin n => G w (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, Matrix.of_apply]
    rfl
  rw [hm,ho] at he
  change _ = parameterScalar (fun x => coefficientJacobian (G x)) (w : Ec)
  rw [parameterScalar_apply]
  exact he

private theorem intrinsic_volume_integral_borel (hg : IsCoefficientMetric G hsr g)
    (p : coordinateBall n s) {F : coordinateBall n s → ℝ} (hc : Continuous F)
    (hF : HasCompactSupport F) :
    (∫ z, F z ∂riemannianVolumeMeasure (𝓡 n) _ g) =
      ∫ z in ball 0 s, limitVolumeDensity G z * parameterScalar F z := by
  let c : ℝ := Measure.addHaarScalarFactor (modelHaar (E := Ec)) volume
  have hHaar : modelHaar (E := Ec) = ENNReal.ofReal c • (volume : Measure Ec) := by
    let b := stdOrthonormalBasis ℝ Ec
    dsimp only [c]
    rw [modelHaar_addHaarScalarFactor_eq_abs_det b]
    exact modelHaar_eq_det_smul_volume b
  have hU : tsupport F ⊆ (chartAt Ec p).source := by
    rw [← extChartAt_source (𝓡 n),extChartAt_opens_source]
    exact subset_univ _
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset g p hF hU
    hc.aestronglyMeasurable, extChartAt_opens_target, hHaar, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (NNReal.coe_nonneg _), ← integral_smul]
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro x hx
  let z : coordinateBall n s := ⟨x,hx⟩
  change c * (chartDensity g p ((extChartAt (𝓡 n) p).symm x) *
    F ((extChartAt (𝓡 n) p).symm x)) = limitVolumeDensity G z * parameterScalar F (z : Ec)
  rw [show (extChartAt (𝓡 n) p).symm x = z from extChartAt_opens_symm_apply _ p z]
  rw [← mul_assoc,parameterScalar_apply]
  exact congrArg (· * F z) (density_factor hg p z)

/-- Signed integration on the actual limit coefficient manifold coincides with integration
against the Gram determinant in orthonormal Euclidean parameters. -/
theorem IsCoefficientMetric.integral_volume_eq [mE : MeasurableSpace Ec] [bE : BorelSpace Ec]
    (hg : IsCoefficientMetric G hsr g) (p : coordinateBall n s) {F : coordinateBall n s → ℝ}
    (hc : Continuous F) (hF : HasCompactSupport F) :
    (∫ z, F z ∂riemannianVolumeMeasure (𝓡 n) _ g) =
      ∫ z in ball 0 s, limitVolumeDensity G z * parameterScalar F z := by
  have hm := bE.measurable_eq
  subst mE
  exact intrinsic_volume_integral_borel hg p hc hF

end DifferentialGeometry.HarmonicRadius
