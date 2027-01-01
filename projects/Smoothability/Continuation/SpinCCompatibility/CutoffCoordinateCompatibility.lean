import Continuation.SpinCCompatibility.SmoothSectionCompatibility
import Smoothability.Topology.TangentChiralNativeEmbedding
import Continuation.SpinCCompatibility.Donor.HermitianSectionH1

/-! # Literal cutoff-chart coordinates on both actual spinor carriers -/

noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance CutoffCoordinateCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance CutoffCoordinateCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance CutoffCoordinateCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance CutoffCoordinateCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance CutoffCoordinateCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance CutoffCoordinateCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance CutoffCoordinateCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance CutoffCoordinateCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance CutoffCoordinateCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance CutoffCoordinateCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance CutoffCoordinateCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance CutoffCoordinateCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance CutoffCoordinateCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance CutoffCoordinateCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance CutoffCoordinateCompatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

/-- The original full-spinor coordinates with the donor's literal chart and zero extension. -/
def originalCutoffCoordinates (a b : M) (κ : M → ℝ)
    (ψ : ∀ x, s.spinorCore.Fiber x) : EuStd → S :=
  pushed I a (fun x => κ x • originalCoordinates s b x (ψ x))

/-- The donor's actual cutoff coordinates are the fixed model map of the original coordinates. -/
theorem positiveCutoffCoordinates_coe (a b : M) (κ : M → ℝ)
    (hb : tsupport κ ⊆ s.smoothFrameLiftCover.cover b)
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) (y : EuStd) :
    ((chartCoordinatesLinear I a b κ (positiveSmoothSectionEquiv s ψ) y : Spin4.positiveSpinors) :
      Spin4.SpinorFiber) =
      modelEquiv (originalCutoffCoordinates s a b κ (s.nativePositiveSpinorInclusion ψ) y) := by
  classical
  change ((pushed I a (cutoffCoordinates I b κ (positiveSmoothSectionEquiv s ψ)) y :
    Spin4.positiveSpinors) : Spin4.SpinorFiber) =
      modelEquiv (pushed I a (fun x => κ x • originalCoordinates s b x
        (s.nativePositiveSpinorInclusion ψ x)) y)
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hy, pushed_apply_of_mem I a _ hy]
    let x := (extChartAt I a).symm (toEuclidean.symm y)
    by_cases hκ : κ x = 0
    · change (κ x • _ : Spin4.positiveSpinors).val = modelEquiv (κ x • _)
      rw [hκ, zero_smul, zero_smul, map_zero]
      rfl
    · have hx := hb (subset_tsupport κ hκ)
      have hcoord := positiveFiberEquiv_coordinates s b x hx (ψ x)
      have htriv :
          ((trivializationAt Spin4.positiveSpinors
            (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber b).linearMapAt ℂ x
              (positiveSmoothSectionEquiv s ψ x)) =
          chiralModelEquiv 1 (originalChiralCoordinates s 1 b x (ψ x)) := by
        rw [Trivialization.coe_linearMapAt_of_mem (R := ℂ) _ (show x ∈
          (trivializationAt Spin4.positiveSpinors
            (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber b).baseSet from hx)]
        exact hcoord
      change (κ x • _ : Spin4.positiveSpinors).val =
        modelEquiv (κ x • originalCoordinates s b x (s.nativePositiveSpinorInclusion ψ x))
      rw [htriv]
      change modelEquiv (κ x • (originalChiralCoordinates s 1 b x (ψ x) : S)) = _
      exact congrArg (fun v : S => modelEquiv (κ x • v))
        (originalChiralCoordinates_inclusion s 1 b x hx (ψ x)).symm
  · rw [pushed_apply_of_notMem I a _ hy, pushed_apply_of_notMem I a _ hy, map_zero]
    rfl

/-- The donor's actual cutoff coordinates are the fixed model map of the original coordinates. -/
theorem negativeCutoffCoordinates_coe (a b : M) (κ : M → ℝ)
    (hb : tsupport κ ⊆ s.smoothFrameLiftCover.cover b)
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) (y : EuStd) :
    ((chartCoordinatesLinear I a b κ (negativeSmoothSectionEquiv s ψ) y : Spin4.negativeSpinors) :
      Spin4.SpinorFiber) =
      modelEquiv (originalCutoffCoordinates s a b κ (s.nativeNegativeSpinorInclusion ψ) y) := by
  classical
  change ((pushed I a (cutoffCoordinates I b κ (negativeSmoothSectionEquiv s ψ)) y :
    Spin4.negativeSpinors) : Spin4.SpinorFiber) =
      modelEquiv (pushed I a (fun x => κ x • originalCoordinates s b x
        (s.nativeNegativeSpinorInclusion ψ x)) y)
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hy, pushed_apply_of_mem I a _ hy]
    let x := (extChartAt I a).symm (toEuclidean.symm y)
    by_cases hκ : κ x = 0
    · change (κ x • _ : Spin4.negativeSpinors).val = modelEquiv (κ x • _)
      rw [hκ, zero_smul, zero_smul, map_zero]
      rfl
    · have hx := hb (subset_tsupport κ hκ)
      have hcoord := negativeFiberEquiv_coordinates s b x hx (ψ x)
      have htriv :
          ((trivializationAt Spin4.negativeSpinors
            (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber b).linearMapAt ℂ x
              (negativeSmoothSectionEquiv s ψ x)) =
          chiralModelEquiv (-1) (originalChiralCoordinates s (-1) b x (ψ x)) := by
        rw [Trivialization.coe_linearMapAt_of_mem (R := ℂ) _ (show x ∈
          (trivializationAt Spin4.negativeSpinors
            (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber b).baseSet from hx)]
        exact hcoord
      change (κ x • _ : Spin4.negativeSpinors).val =
        modelEquiv (κ x • originalCoordinates s b x (s.nativeNegativeSpinorInclusion ψ x))
      rw [htriv]
      change modelEquiv (κ x • (originalChiralCoordinates s (-1) b x (ψ x) : S)) = _
      exact congrArg (fun v : S => modelEquiv (κ x • v))
        (originalChiralCoordinates_inclusion s (-1) b x hx (ψ x)).symm
  · rw [pushed_apply_of_notMem I a _ hy, pushed_apply_of_notMem I a _ hy, map_zero]
    rfl

end Smoothability.SpinSpinCCompatibility
