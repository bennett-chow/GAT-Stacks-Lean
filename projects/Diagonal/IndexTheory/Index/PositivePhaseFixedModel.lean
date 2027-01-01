import IndexTheory.Index.FixedFiniteDimensionalModel
import IndexTheory.Index.PositivePhaseChartData
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PositivePhaseFixedModel
open Set Topology
open scoped ContDiff
open SplitSubmersionLevelSet UniversalPhaseSlice4 PositivePhaseChartData

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u ψ₁ ψ₂ ψ₃ : E} {a₁ a₂ a₃ : P × E}

/-- Coordinates on the literal derivative kernel of an actual positive chart.
The equality premise is exactly the phase index formula with one common
reference Dirac index; its actual geometric producer is separate. -/
def coordinates (A : Data f g u ψ₁ a₁) (k : ℤ)
    (hindex : ((fderiv ℝ g a₁).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₁) a₁).ker.subtypeL).toLinearMap.index=2*k-1) :
    (derivative f g u ψ₁ a₁).ker ≃L[ℝ] EuclideanSpace ℝ (Fin (2*k-1).toNat) := by
  letI := A.finiteKernel
  exact FixedFiniteDimensionalModel.coordinatesOfIndex k (A.dimension.trans hindex)

/-- Exact open parameter domain in the common Euclidean model. -/
def domain (A : Data f g u ψ₁ a₁) (k : ℤ)
    (hindex : ((fderiv ℝ g a₁).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₁) a₁).ker.subtypeL).toLinearMap.index=2*k-1)
    (η : Z) : Set (EuclideanSpace ℝ (Fin (2*k-1).toNat)) :=
  FixedFiniteDimensionalModel.modelDomain (coordinates A k hindex)
    (parameterDomain A.chart ((0,0),η))

theorem isOpen_domain (A : Data f g u ψ₁ a₁) (k : ℤ)
    (hindex : ((fderiv ℝ g a₁).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₁) a₁).ker.subtypeL).toLinearMap.index=2*k-1)
    (η : Z) : IsOpen (domain A k hindex η) :=
  FixedFiniteDimensionalModel.isOpen_modelDomain _ (isOpen_parameterDomain A.chart ((0,0),η))

/-- The genuine positive phase-and-curvature fiber has the common Euclidean
coordinates, with exactly the same underlying representatives. -/
def fiberHomeomorph (A : Data f g u ψ₁ a₁) (k : ℤ)
    (hindex : ((fderiv ℝ g a₁).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₁) a₁).ker.subtypeL).toLinearMap.index=2*k-1)
    (η : Z) :
    {x : P × E // x ∈ A.chart.source ∧ x ∈ phaseSliceSet f u (innerSL ℂ ψ₁) ∧ g x=η} ≃ₜ
      domain A k hindex η :=
  (A.fiberHomeomorph η).trans
    (FixedFiniteDimensionalModel.domainHomeomorph (coordinates A k hindex)
      (parameterDomain A.chart ((0,0),η)))

variable [IsScalarTower ℝ ℂ E]

/-- Changes between distinct physical positive-phase choices in the SAME
Euclidean model, transported from the proved genuine kernel transitions. -/
def coordinateChange (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (k : ℤ)
    (hA : ((fderiv ℝ g a₁).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₁) a₁).ker.subtypeL).toLinearMap.index=2*k-1)
    (hB : ((fderiv ℝ g a₂).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₂) a₂).ker.subtypeL).toLinearMap.index=2*k-1)
    (η : Z) (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
      g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η)) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (2*k-1).toNat))
      (EuclideanSpace ℝ (Fin (2*k-1).toNat)) :=
  FixedFiniteDimensionalModel.conjugate (coordinates A k hA) (coordinates B k hB)
    (A.coordinateChange B η hS)

theorem coordinateChange_smooth (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (k : ℤ)
    (hA : ((fderiv ℝ g a₁).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₁) a₁).ker.subtypeL).toLinearMap.index=2*k-1)
    (hB : ((fderiv ℝ g a₂).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₂) a₂).ker.subtypeL).toLinearMap.index=2*k-1)
    (η : Z) (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
      g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η)) :
    ContDiffOn ℝ ∞ (coordinateChange A B k hA hB η hS)
      (coordinateChange A B k hA hB η hS).source ∧
    ContDiffOn ℝ ∞ (coordinateChange A B k hA hB η hS).symm
      (coordinateChange A B k hA hB η hS).target :=
  FixedFiniteDimensionalModel.conjugate_smooth _ _ _
    (A.coordinateChange_smooth B η hS).1 (A.coordinateChange_smooth B η hS).2

/-- The model-coordinate change preserves the exact normalized representative. -/
theorem coordinateChange_representative
    (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (k : ℤ)
    (hA : ((fderiv ℝ g a₁).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₁) a₁).ker.subtypeL).toLinearMap.index=2*k-1)
    (hB : ((fderiv ℝ g a₂).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₂) a₂).ker.subtypeL).toLinearMap.index=2*k-1)
    (η : Z) (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
      g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η))
    {v : EuclideanSpace ℝ (Fin (2*k-1).toNat)}
    (hv : v ∈ (coordinateChange A B k hA hB η hS).source) :
    parametrization B.chart ((0,0),η)
      ((coordinates B k hB).symm (coordinateChange A B k hA hB η hS v))=
    PhysicalPhaseTransition.normalize u (innerSL ℂ ψ₂)
      (parametrization A.chart ((0,0),η) ((coordinates A k hA).symm v)) :=
  FixedFiniteDimensionalModel.conjugate_representation _ _ _ _ _ _
    (A.compatible B η hS).2.2.1 hv

/-- The exact three-chart cocycle survives fixed-model transport. -/
theorem coordinateChange_cocycle
    (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (C : Data f g u ψ₃ a₃) (k : ℤ)
    (hA : ((fderiv ℝ g a₁).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₁) a₁).ker.subtypeL).toLinearMap.index=2*k-1)
    (hB : ((fderiv ℝ g a₂).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₂) a₂).ker.subtypeL).toLinearMap.index=2*k-1)
    (hC : ((fderiv ℝ g a₃).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₃) a₃).ker.subtypeL).toLinearMap.index=2*k-1)
    (η : Z) (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
      g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η))
    {v : EuclideanSpace ℝ (Fin (2*k-1).toNat)}
    (hv : v ∈ (coordinateChange A B k hA hB η hS).source) :
    coordinateChange B C k hB hC η hS (coordinateChange A B k hA hB η hS v)=
      coordinateChange A C k hA hC η hS v := by
  change (coordinates C k hC) (B.coordinateChange C η hS
    ((coordinates B k hB).symm ((coordinates B k hB)
      (A.coordinateChange B η hS ((coordinates A k hA).symm v)))))=
    (coordinates C k hC) (A.coordinateChange C η hS ((coordinates A k hA).symm v))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  exact (A.compatible B η hS).2.2.2 ψ₃ a₃ C _ hv

end IndexTheory.Index.PositivePhaseFixedModel
#lint- only unusedArguments simpNF synTaut
