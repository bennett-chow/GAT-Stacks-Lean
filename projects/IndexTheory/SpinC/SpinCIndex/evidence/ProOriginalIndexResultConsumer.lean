import SpinCIndex.evidence.ProIntegratedRemainderPredicateConsumer
import SpinCIndex.evidence.ProOriginalDiagonalPredicateConsumer
import SpinCIndex.evidence.ProOriginalIndexTraceConsumer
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
open IndexTheory.Index.HermitianSectionL2 ContinuousLinearMap
open IndexTheory.SpinCIndex.ProIntegratedRemainderPredicateConsumer
namespace IndexTheory.SpinCIndex.ProOriginalIndexResultConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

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

/-- Transparent OUTPUT statement of the original index-to-coefficient theorem.
The index is the independently defined complex quotient-cokernel index of Dp;
all coefficient values are fixed by the original local geometry. The error
estimate has its separate theorem, so it is not repeated in this final output. -/
def OriginalIndexCoefficientResult
    {Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    {Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (q : ι → ∀ p, MetricTangentCoframe g p)
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (q (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    {Vp : Type*} [NormedAddCommGroup Vp] [NormedSpace ℂ Vp]
    (Dp : Vp →L[ℂ] NegativeL2Space C g) : Prop :=
    IsFredholm Dp ∧
    ∃ Up : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x,
      ∃ Un : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x,
        OriginalDiagonalFamilies g hEnorm A (Kp := Kp) (Kn := Kn)
          q branches data Vcenter centers Up Un ∧
        (∀ k : ℕ, Integrable (fiberSupertrace (Up k) (Un k))
          (riemannianVolumeMeasure I M g)) ∧
        (∫ x, fiberSupertrace (Up 0) (Un 0) x ∂riemannianVolumeMeasure I M g) = 0 ∧
        (∫ x, fiberSupertrace (Up 1) (Un 1) x ∂riemannianVolumeMeasure I M g) = 0 ∧
        (Dp.toLinearMap.index : ℝ) = ((4 * Real.pi)^2)⁻¹ *
          ∫ x, fiberSupertrace (Up 2) (Un 2) x ∂riemannianVolumeMeasure I M g

/-- Pack proved components into the transparent public OUTPUT. -/
theorem originalIndexCoefficientResult_of_components
    {Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    {Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (q : ι → ∀ p, MetricTangentCoframe g p)
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (q (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    {Vp : Type*} [NormedAddCommGroup Vp] [NormedSpace ℂ Vp]
    (Dp : Vp →L[ℂ] NegativeL2Space C g)
    (Up : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x)
    (Un : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x)
    (horig : OriginalDiagonalFamilies g hEnorm A (Kp := Kp) (Kn := Kn)
      q branches data Vcenter centers Up Un)
    (hU : ∀ k : ℕ, Integrable (fiberSupertrace (Up k) (Un k))
      (riemannianVolumeMeasure I M g))
    (hc : IsFredholm Dp ∧
      (∫ x, fiberSupertrace (Up 0) (Un 0) x ∂riemannianVolumeMeasure I M g) = 0 ∧
      (∫ x, fiberSupertrace (Up 1) (Un 1) x ∂riemannianVolumeMeasure I M g) = 0 ∧
      (Dp.toLinearMap.index : ℝ) = ((4 * Real.pi)^2)⁻¹ *
        ∫ x, fiberSupertrace (Up 2) (Un 2) x ∂riemannianVolumeMeasure I M g) :
    OriginalIndexCoefficientResult g hEnorm A (Kp := Kp) (Kn := Kn) q branches data Vcenter centers Dp :=
  ⟨hc.1, Up, Un, horig, hU, hc.2⟩

#check @originalIndexCoefficientResult_of_components
#print axioms originalIndexCoefficientResult_of_components

/-- Composition of the PROVED original family producer and PROVED analytic
index consumer. Both intermediate outputs are supplied by theorem applications
in the public natural-input theorem, not by new primary geometry assumptions. -/
theorem originalIndexCoefficientResult_of_integrated_families
    {Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    {Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (q : ι → ∀ p, MetricTangentCoframe g p)
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (q (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    {Vp : Type*} [NormedAddCommGroup Vp] [NormedSpace ℂ Vp]
    (Dp : Vp →L[ℂ] NegativeL2Space C g)

    {Hp : ℝ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x}
    {Hn : ℝ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x}
    (hfam : ∃ Up : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x,
      ∃ Un : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x,
        OriginalDiagonalFamilies g hEnorm A (Kp := Kp) (Kn := Kn)
          q branches data Vcenter centers Up Un ∧
        IntegratedDiagonalRemainder4 (riemannianVolumeMeasure I M g) Hp Hn Up Un)
    (hindex : ∀ Up : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x,
      ∀ Un : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x,
        IntegratedDiagonalRemainder4 (riemannianVolumeMeasure I M g) Hp Hn Up Un →
        IsFredholm Dp ∧
        (∫ x, fiberSupertrace (Up 0) (Un 0) x ∂riemannianVolumeMeasure I M g) = 0 ∧
        (∫ x, fiberSupertrace (Up 1) (Un 1) x ∂riemannianVolumeMeasure I M g) = 0 ∧
        (Dp.toLinearMap.index : ℝ) = ((4 * Real.pi)^2)⁻¹ *
          ∫ x, fiberSupertrace (Up 2) (Un 2) x ∂riemannianVolumeMeasure I M g) :
    OriginalIndexCoefficientResult g hEnorm A (Kp := Kp) (Kn := Kn)
      q branches data Vcenter centers Dp := by
  obtain ⟨Up, Un, horig, hrem⟩ := hfam
  exact originalIndexCoefficientResult_of_components g hEnorm A (Kp := Kp) (Kn := Kn)
    q branches data Vcenter centers Dp Up Un horig hrem.choose_spec.2.2.1 (hindex Up Un hrem)

#check @originalIndexCoefficientResult_of_integrated_families
#print axioms originalIndexCoefficientResult_of_integrated_families

#check @OriginalIndexCoefficientResult
#print OriginalIndexCoefficientResult
#print axioms OriginalIndexCoefficientResult
end IndexTheory.SpinCIndex.ProOriginalIndexResultConsumer
