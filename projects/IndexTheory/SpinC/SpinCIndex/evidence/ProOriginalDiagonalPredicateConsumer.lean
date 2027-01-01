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
namespace IndexTheory.SpinCIndex.ProOriginalDiagonalPredicateConsumer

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

/-- Transparent output property: one pair of coefficient families has measurable
complex supertraces and retains every original local source value on ONE chosen
finite-cover center at each point, for both chiralities, all orders and times.
This records an output witness; it is not an extra geometric hypothesis. -/
def OriginalDiagonalFamilies
    {Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    {Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (q : ι → ∀ p, MetricTangentCoframe g p)
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (q (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    (Up : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x)
    (Un : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x) : Prop :=
        (∀ k, Measurable (fiberSupertrace (Ep := C.positiveCore.Fiber) (Em := C.negativeCore.Fiber) (Up k) (Un k))) ∧
        (∀ (N : ℕ) (t : ℝ), Measurable (fiberSupertrace (Ep := C.positiveCore.Fiber) (Em := C.negativeCore.Fiber)
          (diagonalHeatPolynomial4 Up N t)
          (diagonalHeatPolynomial4 Un N t))) ∧
        (∀ x : M, ∃ c ∈ centers, ∃ hx : x ∈ (data c).centerDomain,
          x ∈ closure (Vcenter c) ∧
          (∀ k,
            (∀ η, Up k x η = localPositiveCutoffCoefficient (data c)
              (fun y => (Kp y).restrictScalars ℝ)
              (fun _ => positiveChartCoframe C (C.indexAt c) x η) k ⟨x, hx⟩ x) ∧
            (∀ η, Un k x η = localNegativeCutoffCoefficient (data c)
              (fun y => (Kn y).restrictScalars ℝ)
              (fun _ => negativeChartCoframe C (C.indexAt c) x η) k ⟨x, hx⟩ x)) ∧
          (∀ (N : ℕ) (t : ℝ),
            (∀ η, localPositiveParametrixTime (data c) (fun y => (Kp y).restrictScalars ℝ)
              N (⟨x, hx⟩, positiveChartCoframe C (C.indexAt c) x η) t x =
              diagonalHeatPolynomial4 Up N t x η) ∧
            (∀ η, localNegativeParametrixTime (data c) (fun y => (Kn y).restrictScalars ℝ)
              N (⟨x, hx⟩, negativeChartCoframe C (C.indexAt c) x η) t x =
              diagonalHeatPolynomial4 Un N t x η)))

#check @OriginalDiagonalFamilies
#print axioms OriginalDiagonalFamilies
end IndexTheory.SpinCIndex.ProOriginalDiagonalPredicateConsumer
