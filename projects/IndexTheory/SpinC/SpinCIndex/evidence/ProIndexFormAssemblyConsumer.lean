import SpinCIndex.evidence.ProOriginalIndexResultConsumer
import IndexTheory.Integration.TopFormIntegral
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
namespace IndexTheory.SpinCIndex.ProIndexFormAssemblyConsumer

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

open IndexTheory.SpinCIndex.ProOriginalIndexResultConsumer

/-- Integrate a PROVED pointwise coefficient-to-form comparison for the SAME
coefficient families produced by the original index theorem. This intermediate
engine is applied with proved outputs in the full natural-input consumer. -/
theorem originalIndex_eq_integralTopForm_of_coefficient
    {Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    {Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (q : ι → ∀ p, MetricTangentCoframe g p)
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (q (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    {Vp : Type*} [NormedAddCommGroup Vp] [NormedSpace ℂ Vp]
    (Dp : Vp →L[ℂ] NegativeL2Space C g)
    (o : ManifoldOrientation I M 4) (β : DifferentialForm I M 4)
    (hindex : OriginalIndexCoefficientResult g hEnorm A (Kp := Kp) (Kn := Kn)
      q branches data Vcenter centers Dp)
    (hdensity : ∀ Up : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x,
      ∀ Un : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x,
        OriginalDiagonalFamilies g hEnorm A (Kp := Kp) (Kn := Kn)
          q branches data Vcenter centers Up Un →
        ∀ x : M, ((4 * Real.pi)^2)⁻¹ * fiberSupertrace (Up 2) (Un 2) x =
          topFormDensity g o β x) :
    IsFredholm Dp ∧ (Dp.toLinearMap.index : ℝ) = integralTopForm g o β := by
  obtain ⟨hFredholm, Up, Un, horig, _, _, _, hvalue⟩ := hindex
  refine ⟨hFredholm, hvalue.trans ?_⟩
  rw [integralTopForm, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (hdensity Up Un horig))

#check @originalIndex_eq_integralTopForm_of_coefficient
#print axioms originalIndex_eq_integralTopForm_of_coefficient
end IndexTheory.SpinCIndex.ProIndexFormAssemblyConsumer
