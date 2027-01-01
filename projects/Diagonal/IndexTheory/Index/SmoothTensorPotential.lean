import IndexTheory.Index.TensorPotential
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.TensorRS
import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds

/-!
# Smooth tensor endomorphisms produce bounded L2 potentials

A smooth section of the existing tensor hom bundle acts on smooth covariant
tensors. Compactness gives a uniform pointwise bound, integration gives an L2
bound, and completion gives an actual bounded operator on the existing tensor
L2 space. Pointwise metric symmetry then gives a selfadjoint operator and the
shifted compact resolvent constructed in `TensorPotential`.

No weak regularity or identification with a Hodge/Dirac realization is asserted.
-/

noncomputable section

namespace IndexTheory.Index

open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.TensorMetric
open MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine pointwise tensor-hom action on the smooth L2 core. -/
def tensorFieldCoreAction (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) : SmoothCcTensor g 0 s →ₗ[ℝ] SmoothCcTensor g 0 s where
  toFun := ccOperatorFieldComp g 0 s s Φ
  map_add' := operatorFieldComposition_add_right g 0 s s Φ
  map_smul' := fun c u => operatorFieldComposition_smul_right g 0 s s c Φ u

/-- Compactness of the manifold supplies the bound; it is not an extra
analytic assumption on the endomorphism field. -/
theorem tensorFieldCoreAction_exists_bound (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SmoothCcTensor g 0 s,
      ‖tensorFieldCoreAction g s Φ u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_riemannianFiberNormSq_operatorFieldComposition_le g 0 s s Φ
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun u => ?_⟩
  have hsquare : ‖tensorFieldCoreAction g s Φ u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq]
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => riemannianFiberNormSq_nonneg g 0 s x _)
      ((integrable_riemannianFiberNormSq_toSection g 0 s u).const_mul C)
    exact Filter.Eventually.of_forall (hbound u)
  have hnonneg : 0 ≤ Real.sqrt C * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply le_of_sq_le_sq _ hnonneg
  calc
    ‖tensorFieldCoreAction g s Φ u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := hsquare
    _ = (Real.sqrt C * ‖u‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC]

/-- The smooth-core action bundled with the produced L2 continuity proof. -/
def tensorFieldCoreContinuous (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) : SmoothCcTensor g 0 s →L[ℝ] SmoothCcTensor g 0 s :=
  (tensorFieldCoreAction g s Φ).mkContinuousOfExistsBound
    (by obtain ⟨C, _, hC⟩ := tensorFieldCoreAction_exists_bound g s Φ; exact ⟨C, hC⟩)

/-- The actual L2 multiplication operator of a smooth tensor endomorphism. -/
def tensorFieldPotential (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) : TensorL2 0 s g →L[ℝ] TensorL2 0 s g :=
  (tensorFieldCoreContinuous g s Φ).completion

@[simp] theorem tensorFieldPotential_apply_coe (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) (u : SmoothCcTensor g 0 s) :
    tensorFieldPotential g s Φ (u : TensorL2 0 s g) =
      (ccOperatorFieldComp g 0 s s Φ u : TensorL2 0 s g) :=
  ContinuousLinearMap.completion_apply_coe _ _

/-- Pointwise symmetry relative to the actual tensor metric. -/
def tensorFieldSymmetric (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) : Prop :=
  ∀ (x : M) (u v : TensorRSSpace 0 s I x),
    tensorInnerPointwise g 0 s x
      (TensorRSSpace.toModel ((Φ.toSection x).comp u)) (TensorRSSpace.toModel v) =
    tensorInnerPointwise g 0 s x
      (TensorRSSpace.toModel u) (TensorRSSpace.toModel ((Φ.toSection x).comp v))

theorem tensorFieldCoreContinuous_symmetric (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) (hΦ : tensorFieldSymmetric g s Φ) :
    (tensorFieldCoreContinuous g s Φ).toLinearMap.IsSymmetric := by
  intro u v
  change tensorL2Inner g 0 s (ccOperatorFieldComp g 0 s s Φ u).toFun v.toFun =
    tensorL2Inner g 0 s u.toFun (ccOperatorFieldComp g 0 s s Φ v).toFun
  unfold tensorL2Inner
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => hΦ x (u.toSection x) (v.toSection x))

theorem tensorFieldPotential_isSelfAdjoint (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) (hΦ : tensorFieldSymmetric g s Φ) :
    IsSelfAdjoint (tensorFieldPotential g s Φ) :=
  completedPotential_isSelfAdjoint _ (tensorFieldCoreContinuous_symmetric g s Φ hΦ)


/-- The actual shifted weak resolvent for multiplication by the smooth field. -/
def tensorFieldResolvent [I.Boundaryless] (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) : TensorL2 0 s g →L[ℝ] TensorL2 0 s g :=
  tensorPotentialResolvent g 0 s (tensorFieldPotential g s Φ)

theorem tensorFieldResolvent_isCompactOperator [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) : IsCompactOperator (tensorFieldResolvent g s Φ) :=
  tensorPotentialResolvent_isCompactOperator g 0 s _

/-- The symmetry hypothesis is pointwise geometry; the L2 conclusion is produced. -/
theorem tensorFieldResolvent_isSelfAdjoint [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) (hΦ : tensorFieldSymmetric g s Φ) :
    IsSelfAdjoint (tensorFieldResolvent g s Φ) :=
  tensorPotentialResolvent_isSelfAdjoint g 0 s _
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (tensorFieldPotential_isSelfAdjoint g s Φ hΦ))

theorem tensorFieldResolvent_injective [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (s : ℕ) (Φ : SmoothCcTensor g s s) :
    Function.Injective (tensorFieldResolvent g s Φ) :=
  tensorPotentialResolvent_injective g 0 s _

theorem tensorFieldResolvent_nonnegative [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (s : ℕ) (Φ : SmoothCcTensor g s s)
    (f : TensorL2 0 s g) : 0 ≤ ⟪tensorFieldResolvent g s Φ f, f⟫_ℝ :=
  tensorPotentialResolvent_nonnegative g 0 s _ f

/-- The smooth-core bilinear form contains the genuine pointwise tensor action. -/
theorem tensorFieldPotentialEnergyForm_smooth [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (s : ℕ) (Φ : SmoothCcTensor g s s)
    (S T : SmoothCcTensorH1 g 0 s) :
    tensorPotentialEnergyForm g 0 s (tensorFieldPotential g s Φ)
        (S : TensorH1Compl g 0 s) (T : TensorH1Compl g 0 s) =
      (∫ x, tensorCovDerivPointwiseInner g 0 s S.toCcTensor T.toCcTensor x
        ∂riemannianVolumeMeasure I M g) +
      tensorL2Inner g 0 s (ccOperatorFieldComp g 0 s s Φ S.toCcTensor).toFun
        T.toCcTensor.toFun +
      (1 + ‖tensorFieldPotential g s Φ‖) *
        tensorL2Inner g 0 s S.toCcTensor.toFun T.toCcTensor.toFun := by
  rw [tensorPotentialEnergyForm_smooth, tensorFieldPotential_apply_coe]
  simp only [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]

end IndexTheory.Index
