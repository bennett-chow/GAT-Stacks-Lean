import RicciFlow.CheegerNaber2015.PoissonHessian.ChartMeasure

/-! Signed integration in the harmonic parameters with ordinary Euclidean Lebesgue measure. -/
noncomputable section
open Manifold Metric Set MeasureTheory Function
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Integral.Measure

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric (𝓡 n) M}
  {p : M} {r : ℝ} {φ : OpenPartialHomeomorph (Coordinates n) M}
private local instance : MeasurableSpace (Coordinates n) := borel _
private local instance : BorelSpace (Coordinates n) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The Jacobian in the standard orthonormal coordinates, relative to Lebesgue volume. -/
def parameterVolumeDensity (g : SmoothRiemannianMetric (𝓡 n) M) (φ : Coordinates n → M)
    (z : Coordinates n) : ℝ := Real.sqrt (Matrix.of fun i j => coefficient g φ i j z).det

/-- The exact signed integral in a harmonic chart, including the normalization of the
standard Euclidean volume and the restriction to the actual support. -/
private theorem IsChart.integral_eq_parameterVolumeDensity_borel (h : IsChart g p r φ) {F : M → ℝ}
    {K : Set (Coordinates n)} (hK : MeasurableSet K) (hKr : K ⊆ ball 0 r)
    (hF : Continuous F) (hs : support F ⊆ φ '' K) :
    (∫ x, F x ∂riemannianVolumeMeasure (𝓡 n) M g) =
      ∫ z in K, parameterVolumeDensity g φ z * F (φ z) := by
  let c : ℝ := Measure.addHaarScalarFactor (modelHaar (E := Coordinates n)) volume
  have hc : 0 ≤ c := NNReal.coe_nonneg _
  have hHaar : modelHaar (E := Coordinates n) = ENNReal.ofReal c • (volume : Measure _) := by
    let b := stdOrthonormalBasis ℝ (Coordinates n)
    dsimp only [c]
    rw [modelHaar_addHaarScalarFactor_eq_abs_det b]
    exact modelHaar_eq_det_smul_volume b
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => Function.notMem_support.mp (fun hFx => hx (hs hFx)))]
  rw [integral_image_eq_integral_paramDensity_smul g isOpen_ball hK hKr (h.smooth.of_le (by simp))
    (φ.injOn.mono (hKr.trans h.source_subset)) F hF.aestronglyMeasurable, hHaar,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc, ← integral_smul]
  apply setIntegral_congr_fun hK
  intro z _
  have he := modelHaarScalarFactor_mul_paramDensity g φ z (EuclideanSpace.basisFun (Fin n) ℝ)
  simpa only [smul_eq_mul, ← mul_assoc, c, parameterVolumeDensity, EuclideanSpace.basisFun_apply,
    coefficient] using congrArg (fun a => a * F (φ z)) he

/-- Signed integration with respect to any Euclidean Borel presentation of the standard
Lebesgue measure. -/
theorem IsChart.integral_eq_parameterVolumeDensity [mX : MeasurableSpace (Coordinates n)]
    [bX : BorelSpace (Coordinates n)] (h : IsChart g p r φ) {F : M → ℝ}
    {K : Set (Coordinates n)} (hK : MeasurableSet K) (hKr : K ⊆ ball 0 r)
    (hF : Continuous F) (hs : support F ⊆ φ '' K) :
    (∫ x, F x ∂riemannianVolumeMeasure (𝓡 n) M g) =
      ∫ z in K, parameterVolumeDensity g φ z * F (φ z) := by
  have hm : mX = borel (Coordinates n) := bX.measurable_eq
  subst mX
  exact h.integral_eq_parameterVolumeDensity_borel hK hKr hF hs

end DifferentialGeometry.HarmonicRadius
