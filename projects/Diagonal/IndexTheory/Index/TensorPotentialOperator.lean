import IndexTheory.Index.TensorPotential
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Mixed

/-!
# The weak resolvent inverts the connection Laplacian with a bounded perturbation

The upstream tensor Green formula identifies the energy form with the genuine
connection Laplacian plus the bounded potential and its scalar shift. A general
bounded operator may be nonlocal; `SmoothTensorPotential` supplies genuine
pointwise multiplication operators. Density
then gives the identity against all H1 tests, and uniqueness gives the inverse
identity. No weak-solution regularity theorem is assumed in this argument.
-/

noncomputable section

namespace IndexTheory.Index

open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Integral.Measure MeasureTheory
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual smooth connection-Laplacian core term plus a bounded L2
perturbation. The upstream raw connection Laplacian has negative sign. -/
def tensorPotentialSmoothOperator (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (S : SmoothCcTensor g r s) :
    TensorL2 r s g :=
  -(rawTensorConnLapSmooth g r s S : TensorL2 r s g) + V (S : TensorL2 r s g) +
    (1 + ‖V‖) • (S : TensorL2 r s g)

/-- The geometric Green identity, including the potential, on smooth tests. -/
theorem tensorPotentialEnergyForm_eq_inner_smoothOperator_smooth
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (S T : SmoothCcTensorH1 g r s) :
    tensorPotentialEnergyForm g r s V (S : TensorH1Compl g r s) (T : TensorH1Compl g r s) =
      ⟪tensorPotentialSmoothOperator g r s V S.toCcTensor,
        (T.toCcTensor : TensorL2 r s g)⟫_ℝ := by
  rw [tensorPotentialEnergyForm_smooth]
  have hgreen := tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs
    g r s S.toCcTensor T.toCcTensor
  rw [tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner] at hgreen
  rw [hgreen]
  simp only [tensorPotentialSmoothOperator, inner_add_left, inner_neg_left,
    real_inner_smul_left, UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]

/-- Density extends the true differential-operator identity to every H1 test. -/
theorem tensorPotentialEnergyForm_eq_inner_smoothOperator
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (S : SmoothCcTensorH1 g r s)
    (v : TensorH1Compl g r s) :
    tensorPotentialEnergyForm g r s V (S : TensorH1Compl g r s) v =
      ⟪tensorPotentialSmoothOperator g r s V S.toCcTensor,
        TensorH1ComplToTensorL2 g r s v⟫_ℝ := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro T
    have hT := TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g r s T
    change TensorH1ComplToTensorL2 g r s (T : TensorH1Compl g r s) = _ at hT
    rw [hT]
    exact tensorPotentialEnergyForm_eq_inner_smoothOperator_smooth g r s V S T

/-- The produced weak solution really inverts the smooth differential expression. -/
theorem tensorPotentialWeakSolution_smoothOperator
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (S : SmoothCcTensorH1 g r s) :
    tensorPotentialWeakSolution g r s V (tensorPotentialSmoothOperator g r s V S.toCcTensor) =
      (S : TensorH1Compl g r s) := by
  symm
  apply tensorPotentialWeakSolution_unique
  exact tensorPotentialEnergyForm_eq_inner_smoothOperator g r s V S

/-- The actual L2 resolvent is a left inverse on the smooth core. -/
theorem tensorPotentialResolvent_smoothOperator
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (S : SmoothCcTensor g r s) :
    tensorPotentialResolvent g r s V (tensorPotentialSmoothOperator g r s V S) =
      (S : TensorL2 r s g) := by
  change TensorH1ComplToTensorL2 g r s
    (tensorPotentialWeakSolution g r s V (tensorPotentialSmoothOperator g r s V S)) = _
  rw [tensorPotentialWeakSolution_smoothOperator g r s V ⟨S⟩]
  exact TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g r s ⟨S⟩

/-- If a weak solution has a smooth representative, its genuine differential
expression equals the forcing. The existence of that representative is separate. -/
theorem tensorPotentialSmoothOperator_eq_of_resolvent_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : TensorL2 r s g →L[ℝ] TensorL2 r s g) (f : TensorL2 r s g)
    (S : SmoothCcTensor g r s)
    (hS : tensorPotentialResolvent g r s V f = (S : TensorL2 r s g)) :
    tensorPotentialSmoothOperator g r s V S = f := by
  apply tensorPotentialResolvent_injective g r s V
  rw [tensorPotentialResolvent_smoothOperator, hS]

end IndexTheory.Index
