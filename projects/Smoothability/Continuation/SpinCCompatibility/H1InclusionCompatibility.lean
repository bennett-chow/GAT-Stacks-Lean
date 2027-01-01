import Continuation.SpinCCompatibility.CompletionIntertwining
import Continuation.SpinCCompatibility.CompletionInclusion
import Continuation.SpinCCompatibility.H1Compatibility
import Continuation.SpinCCompatibility.CompletedNativeCompatibility
import Smoothability.Topology.TangentSpinorH1Faithful
import Smoothability.Topology.TangentSpinorH1Compact

/-! # Compatibility and injectivity of the actual H1 inclusions -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance h1Inclusion_positive_norm : NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance h1Inclusion_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance h1Inclusion_positive_real : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance h1Inclusion_negative_norm : NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance h1Inclusion_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance h1Inclusion_negative_real : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance H1InclusionCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance H1InclusionCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance H1InclusionCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance H1InclusionCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance H1InclusionCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance H1InclusionCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance H1InclusionCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance H1InclusionCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance H1InclusionCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance H1InclusionCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance H1InclusionCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance H1InclusionCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance H1InclusionCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1InclusionCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1InclusionCompatibility_local_15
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

/-- Both actual completed H1-to-L2 inclusions commute with the genuine bundle maps. -/
theorem positiveH1Equiv_inclusion (u : s.spinorH1PositiveSubspace) :
    inclusion I s.metric ρ a b ha hb (positiveH1Equiv s ρ a b ha hb u) =
      positiveL2Equiv s (s.positiveSpinorH1ToL2 u) := by
  borelize M
  exact completed_maps_intertwine (positiveSmoothL2Equiv s) s.positiveSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb) (positiveH1Equiv s ρ a b ha hb)
    (positiveL2Equiv s).toContinuousLinearEquiv (positiveH1Equiv_embedding s ρ a b ha hb)
    s.denseRange_positiveSpinorH1Embedding s.positiveSpinorH1ToL2
    (inclusion I s.metric ρ a b ha hb)
    (fun ψ => (positiveCompletedInclusion_native_embedding s ψ).symm) u

/-- The original completed chiral inclusion is faithful. -/
theorem positiveOriginalH1ToL2_injective : Function.Injective s.positiveSpinorH1ToL2 := by
  intro u v h
  apply Subtype.ext
  exact s.spinorH1ToL2_injective (congrArg Subtype.val h)

/-- The donor's actual graph projection is injective for the constructed spin geometry. -/
theorem positiveDonorH1Inclusion_injective :
    Function.Injective (inclusion (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb) := by
  borelize M
  exact inclusion_injective_of_intertwining (positiveH1Equiv s ρ a b ha hb)
    (positiveL2Equiv s).toContinuousLinearEquiv s.positiveSpinorH1ToL2
    (inclusion I s.metric ρ a b ha hb) (positiveH1Equiv_inclusion s ρ a b ha hb)
    (positiveOriginalH1ToL2_injective s)

/-- Both actual completed H1-to-L2 inclusions commute with the genuine bundle maps. -/
theorem negativeH1Equiv_inclusion (u : s.spinorH1NegativeSubspace) :
    inclusion I s.metric ρ a b ha hb (negativeH1Equiv s ρ a b ha hb u) =
      negativeL2Equiv s (s.negativeSpinorH1ToL2 u) := by
  borelize M
  exact completed_maps_intertwine (negativeSmoothL2Equiv s) s.negativeSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb) (negativeH1Equiv s ρ a b ha hb)
    (negativeL2Equiv s).toContinuousLinearEquiv (negativeH1Equiv_embedding s ρ a b ha hb)
    s.denseRange_negativeSpinorH1Embedding s.negativeSpinorH1ToL2
    (inclusion I s.metric ρ a b ha hb)
    (fun ψ => (negativeCompletedInclusion_native_embedding s ψ).symm) u

/-- The original completed chiral inclusion is faithful. -/
theorem negativeOriginalH1ToL2_injective : Function.Injective s.negativeSpinorH1ToL2 := by
  intro u v h
  apply Subtype.ext
  exact s.spinorH1ToL2_injective (congrArg Subtype.val h)

/-- The donor's actual graph projection is injective for the constructed spin geometry. -/
theorem negativeDonorH1Inclusion_injective :
    Function.Injective (inclusion (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb) := by
  borelize M
  exact inclusion_injective_of_intertwining (negativeH1Equiv s ρ a b ha hb)
    (negativeL2Equiv s).toContinuousLinearEquiv s.negativeSpinorH1ToL2
    (inclusion I s.metric ρ a b ha hb) (negativeH1Equiv_inclusion s ρ a b ha hb)
    (negativeOriginalH1ToL2_injective s)

end Smoothability.SpinSpinCCompatibility
