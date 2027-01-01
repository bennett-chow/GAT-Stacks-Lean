import SpinCIndex.evidence.ProOriginalDiagonalPredicateConsumer
import SpinCIndex.evidence.ProLocalModelCoefficientConsumer
import IndexTheory.SpinCIndex.ComplexChiralAlgebra
import SpinCIndex.evidence.ProPatchedDiagonalFamilyConsumer
import SpinCIndex.evidence.ProDiagonalPolynomialFieldConsumer

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
open IndexTheory.SpinCIndex.ProDiagonalExtensionConsumer
open IndexTheory.SpinCIndex.ProFiniteCoverEnumerationConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProFiniteDiagonalFamilyConsumer
open IndexTheory.SpinCIndex.ProPatchedDiagonalFamilyConsumer
open IndexTheory.SpinCIndex.ProDiagonalPolynomialFieldConsumer
open MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open IndexTheory.SpinCIndex.ProOriginalDiagonalPredicateConsumer
open IndexTheory.SpinCIndex.ProLocalModelCoefficientConsumer
namespace IndexTheory.SpinCIndex.ProPatchedModelTraceConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

local instance : ∀ y, FiniteDimensional ℂ (C.positiveCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber y
local instance : ∀ y, FiniteDimensional ℂ (C.negativeCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber y

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The ONE selected original center gives the SAME model coefficient
supertrace at every order. This is an exact comparison of the recursive
coefficients used by the remainder with those used by the U2 calculation. -/
theorem originalDiagonal_supertrace_eq_localModel
    {Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    {Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (q : ι → ∀ p, MetricTangentCoframe g p)
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (q (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    (Up : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x)
    (Un : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x)
    (hcovp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (hKp : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (Kp y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (hcovn : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (hKn : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (Kn y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (horig : OriginalDiagonalFamilies g hEnorm A (Kp := Kp) (Kn := Kn)
      q branches data Vcenter centers Up Un) :
    ∀ x : M, ∃ c ∈ centers, ∃ hx : x ∈ (data c).centerDomain,
      x ∈ closure (Vcenter c) ∧ ∀ k : ℕ,
        fiberSupertrace (Up k) (Un k) x =
          chiralRealTrace (P := positiveSpinors) (N := negativeSpinors)
            (localPositiveModelCoefficient (data c) hcovp hKp ⟨x, hx⟩ k x,
             localNegativeModelCoefficient (data c) hcovn hKn ⟨x, hx⟩ k x) := by
  intro x
  obtain ⟨c, hc, hx, hxc, hv, _⟩ := horig.2.2 x
  refine ⟨c, hc, hx, hxc, ?_⟩
  intro k
  have hp := localPositiveModelCoefficient_center_trace (data c) hcovp hKp
    ⟨x, hx⟩ k (Up k x) (hv k).1
  have hn := localNegativeModelCoefficient_center_trace (data c) hcovn hKn
    ⟨x, hx⟩ k (Un k x) (hv k).2
  rw [chiralRealTrace_apply, Complex.sub_re]
  change (ContinuousLinearMap.finiteComplexTrace (Up k x)).re -
      (ContinuousLinearMap.finiteComplexTrace (Un k x)).re =
    (ContinuousLinearMap.finiteComplexTrace (F := positiveSpinors)
      (localPositiveModelCoefficient (data c) hcovp hKp ⟨x, hx⟩ k x)).re -
    (ContinuousLinearMap.finiteComplexTrace (F := negativeSpinors)
      (localNegativeModelCoefficient (data c) hcovn hKn ⟨x, hx⟩ k x)).re
  rw [hp, hn]

#check @originalDiagonal_supertrace_eq_localModel
#print axioms originalDiagonal_supertrace_eq_localModel
end IndexTheory.SpinCIndex.ProPatchedModelTraceConsumer
