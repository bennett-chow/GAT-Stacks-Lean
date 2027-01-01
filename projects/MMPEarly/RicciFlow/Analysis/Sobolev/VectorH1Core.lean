/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.TensorInner.VectorCovariantEvaluation
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset

/-!
# Compact smooth tangent cores in intrinsic tensor H¹

The canonical vector evaluation tensor lifts to the existing intrinsic Sobolev
core. Its completed H¹ pairing is physical mass plus actual covariant Dirichlet
energy, and the existing H¹-to-L² map commutes with the vector representation.
All coefficient modules remain general real modules. This constructs neither
dense trial sequences nor a weak adjoint evolution.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The canonical lift of a compact smooth tangent core to the existing H¹ core. -/
def vectorCoreToTensorH1 (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) :
    V →ₗ[ℝ] SmoothCcTensorH1 g 1 0 where
  toFun v := ⟨vectorCoreToTensor g J hJ v⟩
  map_add' u v := by
    apply SmoothCcTensorH1.ext
    exact (vectorCoreToTensor g J hJ).map_add u v
  map_smul' a v := by
    apply SmoothCcTensorH1.ext
    exact (vectorCoreToTensor g J hJ).map_smul a v

/-- The H¹ lift retains exactly the previously constructed compact tensor. -/
@[simp] theorem vectorCoreToTensorH1_toCcTensor (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (v : V) :
    (vectorCoreToTensorH1 g J hJ v).toCcTensor = vectorCoreToTensor g J hJ v := rfl

/-- An injective smooth tangent core remains injective in the canonical H¹ core. -/
theorem vectorCoreToTensorH1_injective (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) :
    Function.Injective (vectorCoreToTensorH1 g J hJ) := by
  intro u v h
  apply vectorCoreToTensor_injective g J hJ hJi
  exact congrArg SmoothCcTensorH1.toCcTensor h

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual vector mass pairings have their spatial integral domain. -/
theorem integrable_vectorCore_mass (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u v : V) :
    Integrable (fun x => g.inner x (J u x) (J v x))
      (riemannianVolumeMeasure I M g) := by
  apply (SmoothCcTensor.integrable_inner_cross
    (vectorCoreToTensor g J hJ u) (vectorCoreToTensor g J hJ v)).congr
  exact Filter.Eventually.of_forall fun x =>
    tensorInnerPointwise_interiorProduct_zero g x (J u x) (J v x)

variable [I.Boundaryless]

/-- Actual covariant-gradient pairings have their spatial integral domain. -/
theorem integrable_vectorCore_covariant (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u v : V) :
    Integrable (fun x =>
      (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun (J u) x).toLinearMap
        ((LeviCivita g).toFun (J v) x).toLinearMap)
      (riemannianVolumeMeasure I M g) := by
  apply (tensorCovDerivPointwiseInner_integrable g 1 0
    (vectorCoreToTensor g J hJ u) (vectorCoreToTensor g J hJ v)).congr
  exact Filter.Eventually.of_forall fun x =>
    tensorCovDerivPointwiseInner_vectorCoreToTensor g J hJ u v x

/-- The existing completed H¹-to-L² map agrees with the canonical vector L² map. -/
theorem TensorH1ComplToTensorL2_vectorCoreToTensorH1
    (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (v : V) :
    TensorH1ComplToTensorL2 g 1 0
      (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ v)) =
      (vectorCoreToTensor g J hJ v : TensorL2 1 0 g) :=
  TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 1 0
    (vectorCoreToTensorH1 g J hJ v)

/-- The completed H¹ pairing equals actual physical mass plus the actual
Levi-Civita Hom-metric Dirichlet pairing, with coefficient one. -/
theorem inner_vectorCoreToTensorH1 (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (u v : V) :
    ⟪smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ u),
      smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ v)⟫_ℝ =
      (∫ x, g.inner x (J u x) (J v x) ∂riemannianVolumeMeasure I M g) +
      ∫ x, (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun (J u) x).toLinearMap
        ((LeviCivita g).toFun (J v) x).toLinearMap
        ∂riemannianVolumeMeasure I M g := by
  simp only [smoothToTensorH1Compl_apply, UniformSpace.Completion.inner_coe,
    SmoothCcTensorH1.inner_def, tensorH1Inner_def, vectorCoreToTensorH1_toCcTensor]
  have hm := inner_vectorCoreToTensor g J hJ u v
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def] at hm
  rw [hm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    tensorCovDerivPointwiseInner_vectorCoreToTensor g J hJ u v x)

/-- Equality in the completed H¹ space separates an injective smooth tangent
core, including in ambient dimension zero. -/
theorem smoothToTensorH1Compl_vectorCoreToTensorH1_injective
    (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) :
    Function.Injective (fun v =>
      smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g J hJ v)) := by
  intro u v h
  apply vectorCoreToTensor_injective g J hJ hJi
  apply SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq
  have he := congrArg (TensorH1ComplToTensorL2 g 1 0) h
  simpa only [TensorH1ComplToTensorL2_vectorCoreToTensorH1,
    SmoothCcTensor.toL2_apply] using he

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
