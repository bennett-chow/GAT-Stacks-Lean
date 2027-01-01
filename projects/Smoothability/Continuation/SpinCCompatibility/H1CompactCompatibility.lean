import Continuation.SpinCCompatibility.H1InclusionCompatibility
import Continuation.SpinCCompatibility.CompletionInclusion
import Continuation.SpinCCompatibility.H1Compatibility
import Continuation.SpinCCompatibility.CompletedNativeCompatibility
import Smoothability.Topology.TangentSpinorH1Faithful
import Smoothability.Topology.TangentSpinorH1Compact

/-! # Compactness of the actual chiral H1 inclusions -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance h1Compact_positive_norm : NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance h1Compact_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance h1Compact_positive_real : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance h1Compact_negative_norm : NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance h1Compact_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance h1Compact_negative_real : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance H1CompactCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance H1CompactCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance H1CompactCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance H1CompactCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance H1CompactCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance H1CompactCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance H1CompactCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance H1CompactCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance H1CompactCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance H1CompactCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance H1CompactCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance H1CompactCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance H1CompactCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1CompactCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1CompactCompatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

/-- The actual original chiral inclusion is compact by restriction of the accepted full map. -/
theorem isCompact_positiveOriginalH1ToL2 : IsCompactOperator s.positiveSpinorH1ToL2 := by
  have h := s.isCompactOperator_spinorH1ToL2.comp_clm s.spinorH1PositiveSubspace.subtypeL
  exact h.codRestrict (fun u => (s.positiveSpinorH1ToL2 u).property)
    s.spinorL2Negative.isClosed_ker

/-- The literal donor graph projection is compact for the constructed spin geometry. -/
theorem isCompact_positiveDonorH1Inclusion :
    IsCompactOperator (inclusion (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb) := by
  borelize M
  exact inclusion_compact_of_intertwining (positiveH1Equiv s ρ a b ha hb)
    (positiveL2Equiv s).toContinuousLinearEquiv s.positiveSpinorH1ToL2
    (inclusion I s.metric ρ a b ha hb) (positiveH1Equiv_inclusion s ρ a b ha hb)
    (isCompact_positiveOriginalH1ToL2 s)

/-- The actual original chiral inclusion is compact by restriction of the accepted full map. -/
theorem isCompact_negativeOriginalH1ToL2 : IsCompactOperator s.negativeSpinorH1ToL2 := by
  have h := s.isCompactOperator_spinorH1ToL2.comp_clm s.spinorH1NegativeSubspace.subtypeL
  exact h.codRestrict (fun u => (s.negativeSpinorH1ToL2 u).property)
    s.spinorL2Positive.isClosed_ker

/-- The literal donor graph projection is compact for the constructed spin geometry. -/
theorem isCompact_negativeDonorH1Inclusion :
    IsCompactOperator (inclusion (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb) := by
  borelize M
  exact inclusion_compact_of_intertwining (negativeH1Equiv s ρ a b ha hb)
    (negativeL2Equiv s).toContinuousLinearEquiv s.negativeSpinorH1ToL2
    (inclusion I s.metric ρ a b ha hb) (negativeH1Equiv_inclusion s ρ a b ha hb)
    (isCompact_negativeOriginalH1ToL2 s)

end Smoothability.SpinSpinCCompatibility
