/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar

/-!
# Parametric metric volume with orthonormal Lebesgue normalization

The existing parametric area formula uses the model Haar measure attached to
an arbitrary model basis. Its scalar factor cancels the corresponding Gram
determinant factor. The resulting density is the Gram determinant in any
orthonormal basis and integrates against the actual Euclidean volume.
This identity does not assert a Sobolev weak chain rule.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The metric volume density in an orthonormal coordinate basis. -/
def orthonormalParamDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (f : E → M)
    (b : OrthonormalBasis ι ℝ E) (x : E) : ℝ :=
  Real.sqrt (Matrix.of fun i j => g.inner (f x)
    (mfderiv 𝓘(ℝ, E) I f x (b i)) (mfderiv 𝓘(ℝ, E) I f x (b j))).det

/-- The arbitrary model-basis Haar factor cancels exactly against the
basis change in the metric Gram determinant. -/
theorem modelHaarScalarFactor_mul_paramDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (f : E → M)
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    (MeasureTheory.Measure.addHaarScalarFactor (modelHaar (E := E)) volume : ℝ) *
        paramDensity g f x = orthonormalParamDensity g f b x := by
  let L : E →L[ℝ] TangentSpace I (f x) := mfderiv 𝓘(ℝ, E) I f x
  let B := (g.inner (f x)).toBilinForm.comp L.toLinearMap L.toLinearMap
  have hmodel : LinearMap.BilinForm.toMatrix (Tensor.Coordinates.chartModelBasis E) B =
      paramGramMatrix g f x := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, B, L, paramGramMatrix]
    rfl
  have hb : LinearMap.BilinForm.toMatrix b.toBasis B =
      Matrix.of (fun i j => g.inner (f x)
        (mfderiv 𝓘(ℝ, E) I f x (b i)) (mfderiv 𝓘(ℝ, E) I f x (b j))) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, B, L]
    rfl
  simpa only [hmodel, hb, paramDensity, orthonormalParamDensity] using
    modelHaarScalarFactor_mul_sqrt_det_toMatrix B b

/-- The normalized density does not depend on the orthonormal basis. -/
theorem orthonormalParamDensity_eq
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (g : SmoothRiemannianMetric I M) (f : E → M)
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) :
    orthonormalParamDensity g f b = orthonormalParamDensity g f c := by
  funext x
  rw [← modelHaarScalarFactor_mul_paramDensity g f b x,
    ← modelHaarScalarFactor_mul_paramDensity g f c x]

omit [FiniteDimensional ℝ E] in
/-- The orthonormal metric density is nonnegative, including at singular derivatives. -/
theorem orthonormalParamDensity_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (f : E → M)
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    0 ≤ orthonormalParamDensity g f b x := Real.sqrt_nonneg _

/-- On an actual parametrization source the metric density is strictly positive. -/
theorem orthonormalParamDensity_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    (b : OrthonormalBasis ι ℝ E) {x : E} (hx : x ∈ Ψ.source) :
    0 < orthonormalParamDensity g Ψ b x := by
  rw [← modelHaarScalarFactor_mul_paramDensity]
  exact mul_pos (by exact_mod_cast
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (modelHaar (E := E)) volume)
    (paramDensity_pos g Ψ hx)

/-- The orthonormal density is continuous on every open C1 parametrization domain. -/
theorem continuousOn_orthonormalParamDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) {f : E → M} {U : Set E}
    (b : OrthonormalBasis ι ℝ E) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) :
    ContinuousOn (orthonormalParamDensity g f b) U := by
  have heq : orthonormalParamDensity g f b = fun x =>
      (Measure.addHaarScalarFactor (modelHaar (E := E)) volume : ℝ) *
        paramDensity g f x := by
    funext x
    exact (modelHaarScalarFactor_mul_paramDensity g f b x).symm
  rw [heq]
  exact continuousOn_const.mul (continuousOn_paramDensity g hU hf)

/-- Nonnegative scalar integration uses actual orthonormal Lebesgue volume. -/
theorem lintegral_image_param_orthonormal
    [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    (b : OrthonormalBasis ι ℝ E) (φ : M → ℝ≥0∞)
    {S : Set E} (hS : MeasurableSet S) (hsource : S ⊆ Ψ.source) :
    (∫⁻ y in Ψ '' S, φ y ∂riemannianVolumeMeasure I M g) =
      ∫⁻ x in S, ENNReal.ofReal (orthonormalParamDensity g Ψ b x) * φ (Ψ x)
        ∂volume := by
  rw [riemVol_param_lint g Ψ φ hS hsource]
  rw [(modelHaar (E := E)).isAddLeftInvariant_eq_smul volume,
    Measure.restrict_smul, lintegral_smul_measure]
  change ((Measure.addHaarScalarFactor (modelHaar (E := E)) volume : ℝ≥0∞) *
    ∫⁻ x in S, ENNReal.ofReal (paramDensity g Ψ x) * φ (Ψ x) ∂volume) = _
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_congr
  intro x
  rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    modelHaarScalarFactor_mul_paramDensity g Ψ b x]

/-- Integrability is transported with the normalized density as well. -/
theorem integrableOn_image_param_orthonormal_iff
    [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    (b : OrthonormalBasis ι ℝ E) (φ : M → F)
    {S : Set E} (hS : MeasurableSet S) (hsource : S ⊆ Ψ.source)
    (hφ : AEStronglyMeasurable φ
      ((riemannianVolumeMeasure I M g).restrict (Ψ '' S))) :
    IntegrableOn φ (Ψ '' S) (riemannianVolumeMeasure I M g) ↔
      IntegrableOn (fun x => orthonormalParamDensity g Ψ b x • φ (Ψ x)) S volume := by
  rw [integrableOn_image_iff_paramDensity_smul g Ψ.open_source hS hsource
    Ψ.contMDiffOn_toFun (Ψ.injOn.mono hsource) φ hφ]
  let c := MeasureTheory.Measure.addHaarScalarFactor (modelHaar (E := E)) volume
  have hc : 0 < c := MeasureTheory.Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hcreal : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have heq : (fun x => orthonormalParamDensity g Ψ b x • φ (Ψ x)) =
      (c : ℝ) • (fun x => paramDensity g Ψ x • φ (Ψ x)) := by
    funext x
    rw [← modelHaarScalarFactor_mul_paramDensity, mul_smul]
    rfl
  rw [heq]
  change Integrable _ ((modelHaar (E := E)).restrict S) ↔ Integrable _ (volume.restrict S)
  rw [(modelHaar (E := E)).isAddLeftInvariant_eq_smul volume, Measure.restrict_smul]
  change Integrable _ ((c : ℝ≥0∞) • volume.restrict S) ↔ _
  rw [integrable_smul_measure (by exact_mod_cast hc.ne') ENNReal.coe_ne_top,
    integrable_smul_iff hcreal]

/-- Bochner integration uses the same orthonormal density and original volume. -/
theorem integral_image_param_orthonormal
    [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    (b : OrthonormalBasis ι ℝ E) (φ : M → F)
    {S : Set E} (hS : MeasurableSet S) (hsource : S ⊆ Ψ.source)
    (hφ : AEStronglyMeasurable φ
      ((riemannianVolumeMeasure I M g).restrict (Ψ '' S))) :
    (∫ y in Ψ '' S, φ y ∂riemannianVolumeMeasure I M g) =
      ∫ x in S, orthonormalParamDensity g Ψ b x • φ (Ψ x) ∂volume := by
  rw [integral_image_eq_integral_paramDensity_smul g Ψ.open_source hS hsource
    Ψ.contMDiffOn_toFun (Ψ.injOn.mono hsource) φ hφ]
  rw [(modelHaar (E := E)).isAddLeftInvariant_eq_smul volume,
    Measure.restrict_smul, integral_smul_nnreal_measure]
  rw [NNReal.smul_def, ← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [← mul_smul, modelHaarScalarFactor_mul_paramDensity g Ψ b x]

end DifferentialGeometry.Integral.Measure
end
