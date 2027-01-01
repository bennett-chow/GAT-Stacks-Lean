import Continuation.SpinCCompatibility.NativeH1Compatibility
import Continuation.SpinCCompatibility.H1InclusionCompatibility
import Smoothability.Topology.TangentSpinorH1Green

/-! # Green identity on the actual native H1 domains -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance nativeGreenCompatibility_positive_norm :
    NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance nativeGreenCompatibility_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeGreenCompatibility_positive_real :
    NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeGreenCompatibility_negative_norm :
    NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance nativeGreenCompatibility_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance nativeGreenCompatibility_negative_real :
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

local instance NativeGreenCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance NativeGreenCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance NativeGreenCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance NativeGreenCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance NativeGreenCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance NativeGreenCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance NativeGreenCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance NativeGreenCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance NativeGreenCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance NativeGreenCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance NativeGreenCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance NativeGreenCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance NativeGreenCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeGreenCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeGreenCompatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

variable [T2Space M]
private local instance NativeGreenCompatibility_borel : MeasurableSpace M := borel M
private local instance NativeGreenCompatibility_borelSpace : BorelSpace M := ⟨rfl⟩

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

/-- The accepted full Green identity restricts to the actual completed chiral subspaces. -/
theorem original_chiralH1Dirac_green
    (u : s.spinorH1PositiveSubspace) (v : s.spinorH1NegativeSubspace) :
    inner ℂ (s.positiveSpinorH1Dirac u) (s.negativeSpinorH1ToL2 v) =
      inner ℂ (s.positiveSpinorH1ToL2 u) (s.negativeSpinorH1Dirac v) := by
  exact s.spinorH1Dirac_green u.val v.val

/-- The literal native H1 extensions satisfy Green's identity with their actual graph inclusions. -/
theorem positive_negativeNativeH1Dirac_green
    (u : H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb)
    (v : H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb) :
    inner ℂ (positiveNativeH1Dirac s ρ a b ha hb u) (inclusion I s.metric ρ a b ha hb v) =
      inner ℂ (inclusion I s.metric ρ a b ha hb u) (negativeNativeH1Dirac s ρ a b ha hb v) := by
  let x := (positiveH1Equiv s ρ a b ha hb).symm u
  let y := (negativeH1Equiv s ρ a b ha hb).symm v
  have hdp : positiveNativeH1Dirac s ρ a b ha hb u =
      negativeL2Equiv s (s.positiveSpinorH1Dirac x) :=
    (congrArg (positiveNativeH1Dirac s ρ a b ha hb)
      ((positiveH1Equiv s ρ a b ha hb).apply_symm_apply u)).symm.trans
        (positiveNativeH1Dirac_intertwines s ρ a b ha hb x)
  have hdn : negativeNativeH1Dirac s ρ a b ha hb v =
      positiveL2Equiv s (s.negativeSpinorH1Dirac y) :=
    (congrArg (negativeNativeH1Dirac s ρ a b ha hb)
      ((negativeH1Equiv s ρ a b ha hb).apply_symm_apply v)).symm.trans
        (negativeNativeH1Dirac_intertwines s ρ a b ha hb y)
  have hjp : inclusion I s.metric ρ a b ha hb u =
      positiveL2Equiv s (s.positiveSpinorH1ToL2 x) :=
    (congrArg (inclusion I s.metric ρ a b ha hb)
      ((positiveH1Equiv s ρ a b ha hb).apply_symm_apply u)).symm.trans
        (positiveH1Equiv_inclusion s ρ a b ha hb x)
  have hjn : inclusion I s.metric ρ a b ha hb v =
      negativeL2Equiv s (s.negativeSpinorH1ToL2 y) :=
    (congrArg (inclusion I s.metric ρ a b ha hb)
      ((negativeH1Equiv s ρ a b ha hb).apply_symm_apply v)).symm.trans
        (negativeH1Equiv_inclusion s ρ a b ha hb y)
  calc
    _ = inner ℂ (negativeL2Equiv s (s.positiveSpinorH1Dirac x))
        (negativeL2Equiv s (s.negativeSpinorH1ToL2 y)) := congrArg₂ (inner ℂ) hdp hjn
    _ = inner ℂ (s.positiveSpinorH1Dirac x) (s.negativeSpinorH1ToL2 y) :=
      (negativeL2Equiv s).inner_map_map _ _
    _ = inner ℂ (s.positiveSpinorH1ToL2 x) (s.negativeSpinorH1Dirac y) :=
      original_chiralH1Dirac_green s x y
    _ = inner ℂ (positiveL2Equiv s (s.positiveSpinorH1ToL2 x))
        (positiveL2Equiv s (s.negativeSpinorH1Dirac y)) :=
      ((positiveL2Equiv s).inner_map_map _ _).symm
    _ = _ := congrArg₂ (inner ℂ) hjp.symm hdn.symm

end Smoothability.SpinSpinCCompatibility
