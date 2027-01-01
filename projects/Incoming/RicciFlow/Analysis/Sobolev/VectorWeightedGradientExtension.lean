/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorRelativeForm
import RicciFlow.Analysis.Sobolev.VectorQuotientEnergy

/-! # Actual weighted gradients under native open zero extension -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The canonical native H1 zero extension preserves the actual weighted gradient square. -/
def nativeVectorWeightedGradientExtensionContract
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) : Prop :=
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let q := g.restrictOpen U
  let φU := fun x : U => φ (x : M)
  let hφU := hφ.comp contMDiff_subtype_val
  let J := vectorOpenH1Isometry g U
  ∀ a : TensorH1Compl q 1 0,
    ⟪tensor11L2Mul g φ hφ A hA ha (tensorCovGradL2Compl g 1 0 (J a)),
      tensorCovGradL2Compl g 1 0 (J a)⟫_ℝ =
    ⟪tensor11L2Mul q φU hφU A hA (fun x => ha x) (tensorCovGradL2Compl q 1 0 a),
      tensorCovGradL2Compl q 1 0 a⟫_ℝ

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.VectorField

open private coreEnergy from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
open private compactExtension cov_extension_on cov_extension_off from
  RicciFlow.Analysis.Sobolev.VectorOpenH1Extension in
private lemma weighted_integral_extension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (ha : ∀ x, |φ x| ≤ A)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    (∫ x, φ x * coreEnergy g (compactExtension g U X) (compactExtension g U X) x
        ∂riemannianVolumeMeasure I M g) =
      ∫ x : U, φ x * coreEnergy (g.restrictOpen U) X X x
        ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  let f := fun x => φ x * coreEnergy g (compactExtension g U X) (compactExtension g U X) x
  have hi : Integrable f (riemannianVolumeMeasure I M g) :=
    (integrable_vectorCore_covariant g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support (compactExtension g U X)
      (compactExtension g U X)).bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ ha)
  have hz : ∀ x : M, x ∉ U → f x = 0 := by
    intro x hx
    have he : coreEnergy g (compactExtension g U X) (compactExtension g U X) x = 0 := by
      dsimp only [coreEnergy]
      rw [cov_extension_off g U X x hx]
      exact ((MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).flat _).map_zero
    dsimp only [f]
    rw [he, mul_zero]
  have hm : AEStronglyMeasurable f (Measure.map (Subtype.val : U → M)
      (riemannianVolumeMeasure I U (g.restrictOpen U))) := by
    rw [map_riemannianVolumeMeasure_restrictOpen g U]
    exact hi.aestronglyMeasurable.restrict
  change (∫ x, f x ∂riemannianVolumeMeasure I M g) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← map_riemannianVolumeMeasure_restrictOpen g U,
    integral_map continuous_subtype_val.measurable.aemeasurable hm]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have hX : ((LeviCivita g).toFun (compactExtension g U X).val (x : M)).toLinearMap =
        ((LeviCivita (g.restrictOpen U)).toFun X.val x).toLinearMap := by
      ext v
      exact cov_extension_on g U X x v
    dsimp only [f, coreEnergy]
    rw [hX]
    rfl

open private weighted_gradient_core from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
open private compactExtension extension_unique from
  RicciFlow.Analysis.Sobolev.VectorOpenH1Extension in
/-- Literal native zero extension preserves weighted covariant-gradient integrals. -/
theorem vector_open_H1_weighted_gradient
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) :
    nativeVectorWeightedGradientExtensionContract g U φ hφ A hA ha := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let q := g.restrictOpen U
  let φU := fun x : U => φ (x : M)
  let hφU : ContMDiff I 𝓘(ℝ) ∞ φU := hφ.comp contMDiff_subtype_val
  let J := vectorOpenH1Isometry g U
  change ∀ a : TensorH1Compl q 1 0,
    ⟪tensor11L2Mul g φ hφ A hA ha (tensorCovGradL2Compl g 1 0 (J a)),
      tensorCovGradL2Compl g 1 0 (J a)⟫_ℝ =
    ⟪tensor11L2Mul q φU hφU A hA (fun x => ha x) (tensorCovGradL2Compl q 1 0 a),
      tensorCovGradL2Compl q 1 0 a⟫_ℝ
  intro a
  refine (denseRange_compactTangentTensorH1 q).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  obtain ⟨Y, hY, hJX⟩ := (exists_unique_native_vector_open_H1_extension g U).choose_spec.1.1 X
  rw [extension_unique g U X Y hY] at hJX
  change J (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩) =
    smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g (compactExtension g U X)⟩ at hJX
  have he := congrArg (fun z : TensorH1Compl g 1 0 =>
    ⟪tensor11L2Mul g φ hφ A hA ha (tensorCovGradL2Compl g 1 0 z),
      tensorCovGradL2Compl g 1 0 z⟫_ℝ) hJX
  exact he.trans ((weighted_gradient_core g φ hφ A hA ha (compactExtension g U X)).trans
    ((weighted_integral_extension g U φ hφ A ha X).trans
      (weighted_gradient_core q φU hφU A hA (fun x => ha x) X).symm))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
