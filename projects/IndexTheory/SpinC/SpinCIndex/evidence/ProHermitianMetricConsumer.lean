import IndexTheory.Index.SpinCBundleConnection4
import IndexTheory.SpinCIndex.HermitianBundleMetric

/-! Smoothness and compatibility of the REAL PART of the original Hermitian
spinor metrics. The fiber norms, atlas and connections remain the actual Pro
ones. This proves the metric input of the real parallel-transport engine; it
does not assert smoothness of the covariant derivative or construct a radial
family. No compactness or connectedness is needed for this local bridge. -/

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.ProHermitianMetricConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)

/-- The real part of the original positive Hermitian metric is smooth. -/
theorem originalPositiveRealMetric :
    IsContMDiffRiemannianBundle I ∞ positiveSpinors C.positiveCore.Fiber :=
  isContMDiffRiemannianBundle_of_unitary_atlas
    (fun x₀ x _ v w => C.positiveLocalTriv_inner (C.indexAt x₀) x v w)

/-- The real part of the original negative Hermitian metric is smooth. -/
theorem originalNegativeRealMetric :
    IsContMDiffRiemannianBundle I ∞ negativeSpinors C.negativeCore.Fiber :=
  isContMDiffRiemannianBundle_of_unitary_atlas
    (fun x₀ x _ v w => C.negativeLocalTriv_inner (C.indexAt x₀) x v w)

attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric

variable [I.Boundaryless] (A : SpinCConnectionForms4 C)

/-- The actual positive connection satisfies the pinned real metric predicate,
by its already proved original Hermitian connection identity. -/
theorem originalPositiveConnection_isMetricCompatible :
    A.positiveCovariantDerivative.IsMetricCompatible :=
  isMetricCompatible_of_hermitian_formula
    (fun x₀ x _ v w => C.positiveLocalTriv_inner (C.indexAt x₀) x v w)
    A.positiveCovariantDerivative
    (fun _ _ _ hs ht X => A.positiveCovariantDerivative_metric hs ht X)

/-- The actual negative connection has the same real metric compatibility. -/
theorem originalNegativeConnection_isMetricCompatible :
    A.negativeCovariantDerivative.IsMetricCompatible :=
  isMetricCompatible_of_hermitian_formula
    (fun x₀ x _ v w => C.negativeLocalTriv_inner (C.indexAt x₀) x v w)
    A.negativeCovariantDerivative
    (fun _ _ _ hs ht X => A.negativeCovariantDerivative_metric hs ht X)

#check @originalPositiveRealMetric
#print axioms originalPositiveRealMetric
#check @originalNegativeRealMetric
#print axioms originalNegativeRealMetric
#check @originalPositiveConnection_isMetricCompatible
#print axioms originalPositiveConnection_isMetricCompatible
#check @originalNegativeConnection_isMetricCompatible
#print axioms originalNegativeConnection_isMetricCompatible

end IndexTheory.SpinCIndex.ProHermitianMetricConsumer
