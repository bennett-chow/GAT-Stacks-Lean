/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ScalarEvaluation
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Defs
import RicciFlow.Geometry.Metric.TensorInner.VectorEvaluation

/-!
# Compact smooth tangent cores in intrinsic tensor L2

The representation uses the pinned smooth covector-evaluation field. Compact
support is proved from the fields, so the manifold need not be compact.
The map is linear and preserves injectivity and the actual metric-volume pairing.
No density, surjectivity or first Sobolev identification is asserted here.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology BigOperators InnerProductSpace
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
omit [T2Space M] in
private lemma evaluation_zero (x : M) :
    interiorProduct (𝕜 := ℝ) (I := I) 0 x (0 : TangentSpace I x) = 0 := by
  ext α z
  rw [interior_product_apply]
  change α.toMultilinearMap (Fin.cons 0 z) = 0
  have h : (Fin.cons (0 : TangentSpace I x) z : Fin 1 → TangentSpace I x) =
      fun _ => 0 := by ext i; fin_cases i; rfl
  rw [h]
  exact α.map_coord_zero 0 rfl

/-- Represent a compactly supported smooth vector family by covector evaluation tensors. -/
def vectorCoreToTensor (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) :
    V →ₗ[ℝ] SmoothCcTensor g 1 0 where
  toFun v :=
    { toSection := covectorEvaluationField (J v)
      hasCompactSupport := HasCompactSupport.intro (hJ v) fun x hx => by
        change TensorRSSpace.toModel (interiorProduct 0 x (J v x)) = 0
        have hz : J v x = (0 : TangentSpace I x) :=
          image_eq_zero_of_notMem_tsupport hx
        calc
          _ = TensorRSSpace.toModel (interiorProduct 0 x (0 : TangentSpace I x)) :=
            congrArg (fun w : TangentSpace I x =>
              TensorRSSpace.toModel (interiorProduct 0 x w)) hz
          _ = TensorRSSpace.toModel (0 : TensorRSSpace 1 0 I x) :=
            congrArg TensorRSSpace.toModel (evaluation_zero (I := I) x)
          _ = 0 := TensorRSSpace.toModel_zero }
  map_add' u v := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    ext α z
    change interiorProduct 0 x (J (u + v) x) α z =
      interiorProduct 0 x (J u x) α z + interiorProduct 0 x (J v x) α z
    simp only [J.map_add, ContMDiffSection.coe_add, Pi.add_apply,
      interior_product_apply]
    exact congrArg (fun f => f z) (α.curryLeft.map_add (J u x) (J v x))
  map_smul' a v := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    ext α z
    change interiorProduct 0 x (J (a • v) x) α z = a • interiorProduct 0 x (J v x) α z
    simp only [J.map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      interior_product_apply]
    exact congrArg (fun f => f z) (α.curryLeft.map_smul a (J v x))

/-- The represented tensor evaluates a covector on the original vector field. -/
theorem vectorCoreToTensor_apply (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (v : V) (x : M) (α : Tensor0SSpace 1 I x) :
    tensor0SSpaceEvalScalar (𝕜 := ℝ) x ((vectorCoreToTensor g J hJ v).toSection x α) =
      α (fun _ => J v x) :=
  covectorEvaluationField_apply (J v) x α

/-- An injective smooth vector core remains injective in its canonical tensor representation. -/
theorem vectorCoreToTensor_injective (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) :
    Function.Injective (vectorCoreToTensor g J hJ) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply hJi
  rw [J.map_zero]
  apply ContMDiffSection.ext
  intro x
  change J v x = (0 : TangentSpace I x)
  by_contra hn
  have he := congrArg (fun T : SmoothCcTensor g 1 0 => T.toSection x) hv
  change interiorProduct 0 x (J v x) = 0 at he
  have hp := tensorInnerPointwise_interiorProduct_zero g x (J v x) (J v x)
  rw [he, TensorRSSpace.toModel_zero, tensorInnerPointwise_zero_left] at hp
  exact (ne_of_gt (g.pos x _ hn)) hp.symm

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The completed tensor L2 pairing of represented vectors is the physical mass integral. -/
theorem inner_vectorCoreToTensor (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (u v : V) :
    ⟪(vectorCoreToTensor g J hJ u : TensorL2 1 0 g),
      (vectorCoreToTensor g J hJ v : TensorL2 1 0 g)⟫_ℝ =
      ∫ x, g.inner x (J u x) (J v x) ∂riemannianVolumeMeasure I M g := by
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    tensorInnerPointwise_interiorProduct_zero g x (J u x) (J v x)
end DifferentialGeometry.Integral.L2
end
