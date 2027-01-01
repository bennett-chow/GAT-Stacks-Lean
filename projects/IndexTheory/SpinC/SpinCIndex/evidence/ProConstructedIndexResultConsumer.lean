import SpinCIndex.evidence.ProOriginalIndexResultConsumer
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
open IndexTheory.SpinCIndex.ProOriginalIndexResultConsumer
namespace IndexTheory.SpinCIndex.ProConstructedIndexResultConsumer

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

/-- Transparent OUTPUT with every Air local chart, frame, cutoff and finite
cover constructed. Its index remains the independent complex Fredholm index.
No heat formula, cover or coefficient is a primary input to its producer. -/
def ConstructedOriginalIndexCoefficientResult
    {Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    {Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (q : ι → ∀ p, MetricTangentCoframe g p)
    {Vp : Type*} [NormedAddCommGroup Vp] [NormedSpace ℂ Vp]
    (Dp : Vp →L[ℂ] NegativeL2Space C g) : Prop :=
    ∃ branches : ∀ c : M, DiagonalInverseBranch g hEnorm c,
      ∃ data : ∀ c : M, OriginalLocalSpinorData g hEnorm (q (C.indexAt c))
        (branches c) A (C.indexAt c),
      ∃ Vcenter : M → Set M, ∃ centers : Finset M,
        OriginalIndexCoefficientResult g hEnorm A (Kp := Kp) (Kn := Kn)
          q branches data Vcenter centers Dp

#check @ConstructedOriginalIndexCoefficientResult
#print ConstructedOriginalIndexCoefficientResult
#print axioms ConstructedOriginalIndexCoefficientResult
end IndexTheory.SpinCIndex.ProConstructedIndexResultConsumer
