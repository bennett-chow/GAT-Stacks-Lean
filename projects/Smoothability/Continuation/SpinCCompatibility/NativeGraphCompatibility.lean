import Continuation.SpinCCompatibility.Analysis.ClosedGraphTransport
import Continuation.SpinCCompatibility.Analysis.ClosedGraphControl
import Continuation.SpinCCompatibility.Analysis.GraphNormTransport
import Continuation.SpinCCompatibility.OriginalChiralGraphControl
import Continuation.SpinCCompatibility.NativeH1Compatibility
import Continuation.SpinCCompatibility.H1InclusionCompatibility
import Smoothability.Topology.TangentSpinorH1LowerEstimate
import Mathlib.Topology.MetricSpace.Antilipschitz

/-! # Closed graphs of the literal native H1 Dirac extensions -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance nativeGraphCompatibility_positive_norm :
    NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance nativeGraphCompatibility_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeGraphCompatibility_positive_real :
    NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeGraphCompatibility_negative_norm :
    NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance nativeGraphCompatibility_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance nativeGraphCompatibility_negative_real :
    NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance NativeGraphCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance NativeGraphCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance NativeGraphCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance NativeGraphCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance NativeGraphCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance NativeGraphCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance NativeGraphCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance NativeGraphCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance NativeGraphCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance NativeGraphCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance NativeGraphCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance NativeGraphCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance NativeGraphCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeGraphCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeGraphCompatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

variable [T2Space M]
private local instance NativeGraphCompatibility_borel : MeasurableSpace M := borel M
private local instance NativeGraphCompatibility_borelSpace : BorelSpace M := ⟨rfl⟩

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

/-- The actual native graph norm controls the original finite-cutoff H1 norm. -/
theorem exists_norm_positiveH1_le_nativeDirac_add_L2 :
    ∃ C : NNReal, ∀ u : H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb,
      ‖u‖ ≤ (C : ℝ) * (‖positiveNativeH1Dirac s ρ a b ha hb u‖ +
        ‖inclusion I s.metric ρ a b ha hb u‖) := by
  exact ContinuousLinearEquiv.exists_pair_norm_bound_of_intertwining
    (positiveH1Equiv s ρ a b ha hb) (negativeL2Equiv s) (positiveL2Equiv s)
    s.positiveSpinorH1Dirac s.positiveSpinorH1ToL2
    (positiveNativeH1Dirac s ρ a b ha hb) (inclusion I s.metric ρ a b ha hb)
    (positiveNativeH1Dirac_intertwines s ρ a b ha hb)
    (positiveH1Equiv_inclusion s ρ a b ha hb)
    s.exists_norm_positiveSpinorH1_le_dirac_add_L2

/-- The actual native graph norm controls the original finite-cutoff H1 norm. -/
theorem exists_norm_negativeH1_le_nativeDirac_add_L2 :
    ∃ C : NNReal, ∀ u : H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb,
      ‖u‖ ≤ (C : ℝ) * (‖negativeNativeH1Dirac s ρ a b ha hb u‖ +
        ‖inclusion I s.metric ρ a b ha hb u‖) := by
  exact ContinuousLinearEquiv.exists_pair_norm_bound_of_intertwining
    (negativeH1Equiv s ρ a b ha hb) (positiveL2Equiv s) (negativeL2Equiv s)
    s.negativeSpinorH1Dirac s.negativeSpinorH1ToL2
    (negativeNativeH1Dirac s ρ a b ha hb) (inclusion I s.metric ρ a b ha hb)
    (negativeNativeH1Dirac_intertwines s ρ a b ha hb)
    (negativeH1Equiv_inclusion s ρ a b ha hb)
    s.exists_norm_negativeSpinorH1_le_dirac_add_L2
/-- The native operator has a closed graph in its actual L2 product, with the actual H1 domain. -/
theorem isClosedEmbedding_positiveNativeH1Graph :
    Topology.IsClosedEmbedding
      ((inclusion I s.metric ρ a b ha hb).prod (positiveNativeH1Dirac s ρ a b ha hb)) := by
  exact ContinuousLinearEquiv.isClosedEmbedding_prod_of_intertwining
    (positiveH1Equiv s ρ a b ha hb) (negativeL2Equiv s).toContinuousLinearEquiv
    (positiveL2Equiv s).toContinuousLinearEquiv
    s.positiveSpinorH1Dirac s.positiveSpinorH1ToL2
    (positiveNativeH1Dirac s ρ a b ha hb) (inclusion I s.metric ρ a b ha hb)
    (positiveNativeH1Dirac_intertwines s ρ a b ha hb)
    (positiveH1Equiv_inclusion s ρ a b ha hb)
    s.exists_norm_positiveSpinorH1_le_dirac_add_L2

/-- The native operator has a closed graph in its actual L2 product, with the actual H1 domain. -/
theorem isClosedEmbedding_negativeNativeH1Graph :
    Topology.IsClosedEmbedding
      ((inclusion I s.metric ρ a b ha hb).prod (negativeNativeH1Dirac s ρ a b ha hb)) := by
  exact ContinuousLinearEquiv.isClosedEmbedding_prod_of_intertwining
    (negativeH1Equiv s ρ a b ha hb) (positiveL2Equiv s).toContinuousLinearEquiv
    (negativeL2Equiv s).toContinuousLinearEquiv
    s.negativeSpinorH1Dirac s.negativeSpinorH1ToL2
    (negativeNativeH1Dirac s ρ a b ha hb) (inclusion I s.metric ρ a b ha hb)
    (negativeNativeH1Dirac_intertwines s ρ a b ha hb)
    (negativeH1Equiv_inclusion s ρ a b ha hb)
    s.exists_norm_negativeSpinorH1_le_dirac_add_L2

end Smoothability.SpinSpinCCompatibility
