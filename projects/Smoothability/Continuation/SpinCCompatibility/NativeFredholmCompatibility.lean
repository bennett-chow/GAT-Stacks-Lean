import Continuation.SpinCCompatibility.NativeH1Compatibility
import Smoothability.Topology.TangentChiralIndexParity
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-! # Fredholmness and index parity of the actual native H1 Dirac extensions -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance nativeFredholmCompatibility_positive_norm :
    NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance nativeFredholmCompatibility_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeFredholmCompatibility_positive_real :
    NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeFredholmCompatibility_negative_norm :
    NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance nativeFredholmCompatibility_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance nativeFredholmCompatibility_negative_real :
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

local instance NativeFredholmCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance NativeFredholmCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance NativeFredholmCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance NativeFredholmCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance NativeFredholmCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance NativeFredholmCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance NativeFredholmCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance NativeFredholmCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance NativeFredholmCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance NativeFredholmCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance NativeFredholmCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance NativeFredholmCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance NativeFredholmCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeFredholmCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeFredholmCompatibility_local_15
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

/-- Fredholmness transfers to the independently completed literal donor native operator. -/
theorem isFredholm_positiveNativeH1Dirac :
    ContinuousLinearMap.IsFredholm (positiveNativeH1Dirac s ρ a b ha hb) := by
  borelize M
  rw [positiveNativeH1Dirac_eq_conjugate]
  exact (s.isFredholm_positiveSpinorH1Dirac.comp_equiv
    (positiveH1Equiv s ρ a b ha hb).symm).equiv_comp
      (negativeL2Equiv s).toContinuousLinearEquiv

/-- The complex index of the actual native extension is the accepted original chiral index. -/
theorem index_positiveNativeH1Dirac :
    (positiveNativeH1Dirac s ρ a b ha hb).index = s.positiveSpinorH1Dirac.index := by
  borelize M
  have h2 := ContinuousLinearMap.index_equiv_comp
    (s.positiveSpinorH1Dirac.comp (positiveH1Equiv s ρ a b ha hb).symm.toContinuousLinearMap)
    (negativeL2Equiv s).toContinuousLinearEquiv
  have h1 := ContinuousLinearMap.index_comp_equiv s.positiveSpinorH1Dirac
    (positiveH1Equiv s ρ a b ha hb).symm
  exact (congrArg ContinuousLinearMap.index
    (positiveNativeH1Dirac_eq_conjugate s ρ a b ha hb)).trans (h2.trans h1)

/-- Evenness holds for the same native extension; no numerical signature identity is assumed. -/
theorem even_index_positiveNativeH1Dirac :
    Even (positiveNativeH1Dirac s ρ a b ha hb).index := by
  borelize M
  rw [index_positiveNativeH1Dirac]
  exact s.even_index_positiveSpinorH1Dirac

/-- Fredholmness transfers to the independently completed literal donor native operator. -/
theorem isFredholm_negativeNativeH1Dirac :
    ContinuousLinearMap.IsFredholm (negativeNativeH1Dirac s ρ a b ha hb) := by
  borelize M
  rw [negativeNativeH1Dirac_eq_conjugate]
  exact (s.isFredholm_negativeSpinorH1Dirac.comp_equiv
    (negativeH1Equiv s ρ a b ha hb).symm).equiv_comp
      (positiveL2Equiv s).toContinuousLinearEquiv

/-- The complex index of the actual native extension is the accepted original chiral index. -/
theorem index_negativeNativeH1Dirac :
    (negativeNativeH1Dirac s ρ a b ha hb).index = s.negativeSpinorH1Dirac.index := by
  borelize M
  have h2 := ContinuousLinearMap.index_equiv_comp
    (s.negativeSpinorH1Dirac.comp (negativeH1Equiv s ρ a b ha hb).symm.toContinuousLinearMap)
    (positiveL2Equiv s).toContinuousLinearEquiv
  have h1 := ContinuousLinearMap.index_comp_equiv s.negativeSpinorH1Dirac
    (negativeH1Equiv s ρ a b ha hb).symm
  exact (congrArg ContinuousLinearMap.index
    (negativeNativeH1Dirac_eq_conjugate s ρ a b ha hb)).trans (h2.trans h1)

/-- Evenness holds for the same native extension; no numerical signature identity is assumed. -/
theorem even_index_negativeNativeH1Dirac :
    Even (negativeNativeH1Dirac s ρ a b ha hb).index := by
  borelize M
  rw [index_negativeNativeH1Dirac]
  exact s.even_index_negativeSpinorH1Dirac

end Smoothability.SpinSpinCCompatibility
