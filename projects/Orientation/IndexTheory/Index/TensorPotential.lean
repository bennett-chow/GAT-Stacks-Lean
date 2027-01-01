import IndexTheory.Index.ShiftedPotential
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.CompactInclusion

/-!
# Bounded potentials on the actual PC/GC tensor energy spaces

The compact inclusion is produced by the upstream intrinsic Rellich theorem.
The potential remains an explicit bounded operator on the actual tensor L2
completion. Geometric multiplication potentials and a differential-operator
identification are separate adapters; neither is assumed to be an index theorem.
-/

noncomputable section

namespace IndexTheory.Index

open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev
open DifferentialGeometry.Integral.Measure MeasureTheory
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual tensor H1 inclusion is a contraction. -/
theorem tensorEnergyInclusion_norm_le (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ‖TensorH1ComplToTensorL2 g r s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro S
    change ‖TensorH1ComplToTensorL2 g r s (smoothToTensorH1Compl g r s S)‖ ≤ _
    rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
    simpa using SmoothCcTensorH1.l2Norm_le_one_mul_h1Norm (I := I) (M := M) S

/-- Smooth tensors lie in the image of the energy inclusion and are dense in L2. -/
theorem tensorEnergyInclusion_denseRange (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    DenseRange (TensorH1ComplToTensorL2 g r s) := by
  apply (UniformSpace.Completion.denseRange_coe (α := SmoothCcTensor g r s)).mono
  rintro f ⟨S, rfl⟩
  exact ⟨smoothToTensorH1Compl g r s ⟨S⟩,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g r s ⟨S⟩⟩

/-- The norm-shifted energy form on the existing tensor H1 completion. -/
def tensorPotentialEnergyForm (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) :
    TensorH1Compl g r s →L[ℝ] TensorH1Compl g r s →L[ℝ] ℝ :=
  potentialEnergyForm (TensorH1ComplToTensorL2 g r s) V

/-- On smooth tensors, the energy contains the genuine covariant-gradient
pairing and total scalar shift `1 + ‖V‖`. The initial one comes from H1. -/
theorem tensorPotentialEnergyForm_smooth (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (S T : SmoothCcTensorH1 g r s) :
    tensorPotentialEnergyForm g r s V (S : TensorH1Compl g r s) (T : TensorH1Compl g r s) =
      (∫ x, tensorCovDerivPointwiseInner g r s S.toCcTensor T.toCcTensor x
        ∂riemannianVolumeMeasure I M g) +
      ⟪V (S.toCcTensor : TensorL2 r s g), (T.toCcTensor : TensorL2 r s g)⟫_ℝ +
      (1 + ‖V‖) * tensorL2Inner g r s S.toCcTensor.toFun T.toCcTensor.toFun := by
  have hS := TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g r s S
  have hT := TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g r s T
  change TensorH1ComplToTensorL2 g r s (S : TensorH1Compl g r s) = _ at hS
  change TensorH1ComplToTensorL2 g r s (T : TensorH1Compl g r s) = _ at hT
  simp only [tensorPotentialEnergyForm, potentialEnergyForm_apply, hS, hT,
    shiftedPotential_apply, inner_add_left, real_inner_smul_left,
    UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_def,
    SmoothCcTensor.inner_def, tensorH1Inner_def]
  ring

/-- The produced H1 weak solution for a bounded tensor potential. -/
def tensorPotentialWeakSolution (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) :
    TensorL2 r s g →L[ℝ] TensorH1Compl g r s :=
  potentialWeakSolution (TensorH1ComplToTensorL2 g r s) V

/-- The corresponding bounded resolvent on the existing tensor L2 completion. -/
def tensorPotentialResolvent (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) :
    TensorL2 r s g →L[ℝ] TensorL2 r s g :=
  potentialResolvent (TensorH1ComplToTensorL2 g r s) V

theorem tensorPotentialWeakSolution_equation (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (f : TensorL2 r s g)
    (v : TensorH1Compl g r s) :
    tensorPotentialEnergyForm g r s V (tensorPotentialWeakSolution g r s V f) v =
      ⟪f, TensorH1ComplToTensorL2 g r s v⟫_ℝ :=
  potentialWeakSolution_equation _ V f v

theorem tensorPotentialWeakSolution_unique (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (f : TensorL2 r s g)
    (u : TensorH1Compl g r s)
    (hu : ∀ v, tensorPotentialEnergyForm g r s V u v =
      ⟪f, TensorH1ComplToTensorL2 g r s v⟫_ℝ) :
    u = tensorPotentialWeakSolution g r s V f :=
  potentialWeakSolution_unique _ V f u hu

/-- At zero potential, the produced weak solver agrees with PC/GC's existing
rough-tensor solver. This is equality of the actual continuous linear maps. -/
theorem tensorPotentialWeakSolution_zero [CompactSpace M] (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    tensorPotentialWeakSolution g r s 0 = tensorResolvent g r s := by
  ext f
  symm
  apply tensorPotentialWeakSolution_unique g r s 0 f
  intro v
  have h := tensorResolvent_inner_eq_lpFunctional g r s f v
  simpa [tensorPotentialEnergyForm, potentialEnergyForm_apply, shiftedPotential,
    tensorLpFunctionalCLM_apply, real_inner_comm] using h

theorem tensorPotentialResolvent_zero [CompactSpace M] (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    tensorPotentialResolvent g r s 0 = tensorResolventL2 g r s := by
  change (TensorH1ComplToTensorL2 g r s).comp (tensorPotentialWeakSolution g r s 0) = _
  rw [tensorPotentialWeakSolution_zero]
  rfl

/-- Compactness is unconditional on compact boundaryless manifolds: its input
is the actual geometric Rellich inclusion, not an assumed compact resolvent. -/
theorem tensorPotentialResolvent_isCompactOperator [CompactSpace M] [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) :
    IsCompactOperator (tensorPotentialResolvent g r s V) :=
  potentialResolvent_isCompactOperator _ V
    (tensorH1ComplToTensorL2_isCompactOperator_intrinsic g r s)

theorem tensorPotentialResolvent_isSelfAdjoint (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (V : TensorL2 r s g →L[ℝ] TensorL2 r s g)
    (hV : V.toLinearMap.IsSymmetric) : IsSelfAdjoint (tensorPotentialResolvent g r s V) :=
  potentialResolvent_isSelfAdjoint _ V hV

theorem tensorPotentialResolvent_nonnegative (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (f : TensorL2 r s g) :
    0 ≤ ⟪tensorPotentialResolvent g r s V f, f⟫_ℝ :=
  potentialResolvent_nonnegative _ V f

theorem tensorPotentialResolvent_injective (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) :
    Function.Injective (tensorPotentialResolvent g r s V) :=
  potentialResolvent_injective _ V (tensorEnergyInclusion_denseRange g r s)

theorem tensorPotentialWeakSolution_norm_le (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (f : TensorL2 r s g) :
    ‖tensorPotentialWeakSolution g r s V f‖ ≤ ‖f‖ := by
  have h := potentialWeakSolution_norm_le (TensorH1ComplToTensorL2 g r s) V f
  exact h.trans (by nlinarith [tensorEnergyInclusion_norm_le g r s, norm_nonneg f])

theorem tensorPotentialResolvent_norm_le (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (f : TensorL2 r s g) :
    ‖tensorPotentialResolvent g r s V f‖ ≤ ‖f‖ := by
  have h := (TensorH1ComplToTensorL2 g r s).le_opNorm (tensorPotentialWeakSolution g r s V f)
  change ‖tensorPotentialResolvent g r s V f‖ ≤ _ at h
  refine h.trans ?_
  exact (mul_le_mul_of_nonneg_right (tensorEnergyInclusion_norm_le g r s)
    (norm_nonneg _)).trans (by simpa using tensorPotentialWeakSolution_norm_le g r s V f)

end IndexTheory.Index
