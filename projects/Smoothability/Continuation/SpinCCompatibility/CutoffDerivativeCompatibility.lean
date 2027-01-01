import Continuation.SpinCCompatibility.CutoffCoordinateCompatibility

/-! # Germ and derivative comparison for the actual H1 cutoff graph -/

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

local instance CutoffDerivativeCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance CutoffDerivativeCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance CutoffDerivativeCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance CutoffDerivativeCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance CutoffDerivativeCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance CutoffDerivativeCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance CutoffDerivativeCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance CutoffDerivativeCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance CutoffDerivativeCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance CutoffDerivativeCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance CutoffDerivativeCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance CutoffDerivativeCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance CutoffDerivativeCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance CutoffDerivativeCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance CutoffDerivativeCompatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

/-- The original raw local cutoff coordinates, before Euclidean zero extension. -/
def originalLocalCutoff (a b : M) (κ : M → ℝ)
    (ψ : ∀ x, s.spinorCore.Fiber x) : V → S :=
  fun z => κ ((extChartAt I a).symm z) •
    originalCoordinates s b ((extChartAt I a).symm z) (ψ ((extChartAt I a).symm z))

/-- Zero extension agrees on a whole neighborhood of every actual chart point. -/
theorem originalCutoffCoordinates_germ (a b : M) (κ : M → ℝ)
    (ψ : ∀ x, s.spinorCore.Fiber x) {z : V} (hz : z ∈ (extChartAt I a).target) :
    (fun w => originalCutoffCoordinates s a b κ ψ (toEuclidean w)) =ᶠ[𝓝 z]
      originalLocalCutoff s a b κ ψ := by
  filter_upwards [(isOpen_extChartAt_target (I := I) a).mem_nhds hz] with w hw
  unfold originalCutoffCoordinates originalLocalCutoff
  rw [pushed_apply_of_mem I a _ (show toEuclidean w ∈ chartTargetEuclid (I := I) a from
    ⟨w, hw, rfl⟩), ContinuousLinearEquiv.symm_apply_apply]

/-- Inverse comparison of the actual cutoff coordinates holds as a germ, not only on support. -/
theorem positiveCutoffCoordinates_inverse_germ (a b : M) (κ : M → ℝ)
    (hb : tsupport κ ⊆ s.smoothFrameLiftCover.cover b)
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber)
    {z : V} (hz : z ∈ (extChartAt I a).target) :
    (fun w => modelEquiv.symm
      ((chartCoordinatesLinear I a b κ (positiveSmoothSectionEquiv s ψ) (toEuclidean w) :
        Spin4.positiveSpinors) : Spin4.SpinorFiber)) =ᶠ[𝓝 z]
      originalLocalCutoff s a b κ (s.nativePositiveSpinorInclusion ψ) := by
  have he := originalCutoffCoordinates_germ s a b κ (s.nativePositiveSpinorInclusion ψ) hz
  filter_upwards [he] with w hw
  rw [positiveCutoffCoordinates_coe s a b κ hb ψ,
    ContinuousLinearEquiv.symm_apply_apply]
  exact hw

/-- The actual original local derivative is the inverse fixed model map of donor graph partials. -/
theorem positiveCutoffCoordinates_inverse_fderiv [CompactSpace M]
    (a b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (κ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b)
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber)
    {z : V} (hz : z ∈ (extChartAt I a).target) (v : V) :
    fderiv ℝ (originalLocalCutoff s a b κ (s.nativePositiveSpinorInclusion ψ)) z v =
      modelEquiv.symm
        ((fderiv ℝ (chartCoordinatesLinear I a b κ (positiveSmoothSectionEquiv s ψ))
          (toEuclidean z) (toEuclidean v) : Spin4.positiveSpinors) : Spin4.SpinorFiber) := by
  let f := chartCoordinatesLinear I a b κ (positiveSmoothSectionEquiv s ψ)
  let U := modelEquiv.symm.toContinuousLinearMap.restrictScalars ℝ
  let L := Spin4.positiveSpinors.subtypeL.restrictScalars ℝ
  have hf : DifferentiableAt ℝ f (toEuclidean z) :=
    ((chartCoordinates_contDiff I a b κ.contMDiff ha hb
      (positiveSmoothSectionEquiv s ψ)).differentiable (by simp)).differentiableAt
  have hc := U.hasFDerivAt.comp z (L.hasFDerivAt.comp z
    (hf.hasFDerivAt.comp z (toEuclidean (E := V)).hasFDerivAt))
  have he := positiveCutoffCoordinates_inverse_germ s a b κ hb ψ hz
  have hd := hc.congr_of_eventuallyEq he.symm
  exact congrArg (fun D => D v) hd.fderiv

/-- Inverse comparison of the actual cutoff coordinates holds as a germ, not only on support. -/
theorem negativeCutoffCoordinates_inverse_germ (a b : M) (κ : M → ℝ)
    (hb : tsupport κ ⊆ s.smoothFrameLiftCover.cover b)
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber)
    {z : V} (hz : z ∈ (extChartAt I a).target) :
    (fun w => modelEquiv.symm
      ((chartCoordinatesLinear I a b κ (negativeSmoothSectionEquiv s ψ) (toEuclidean w) :
        Spin4.negativeSpinors) : Spin4.SpinorFiber)) =ᶠ[𝓝 z]
      originalLocalCutoff s a b κ (s.nativeNegativeSpinorInclusion ψ) := by
  have he := originalCutoffCoordinates_germ s a b κ (s.nativeNegativeSpinorInclusion ψ) hz
  filter_upwards [he] with w hw
  rw [negativeCutoffCoordinates_coe s a b κ hb ψ,
    ContinuousLinearEquiv.symm_apply_apply]
  exact hw

/-- The actual original local derivative is the inverse fixed model map of donor graph partials. -/
theorem negativeCutoffCoordinates_inverse_fderiv [CompactSpace M]
    (a b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (κ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b)
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber)
    {z : V} (hz : z ∈ (extChartAt I a).target) (v : V) :
    fderiv ℝ (originalLocalCutoff s a b κ (s.nativeNegativeSpinorInclusion ψ)) z v =
      modelEquiv.symm
        ((fderiv ℝ (chartCoordinatesLinear I a b κ (negativeSmoothSectionEquiv s ψ))
          (toEuclidean z) (toEuclidean v) : Spin4.negativeSpinors) : Spin4.SpinorFiber) := by
  let f := chartCoordinatesLinear I a b κ (negativeSmoothSectionEquiv s ψ)
  let U := modelEquiv.symm.toContinuousLinearMap.restrictScalars ℝ
  let L := Spin4.negativeSpinors.subtypeL.restrictScalars ℝ
  have hf : DifferentiableAt ℝ f (toEuclidean z) :=
    ((chartCoordinates_contDiff I a b κ.contMDiff ha hb
      (negativeSmoothSectionEquiv s ψ)).differentiable (by simp)).differentiableAt
  have hc := U.hasFDerivAt.comp z (L.hasFDerivAt.comp z
    (hf.hasFDerivAt.comp z (toEuclidean (E := V)).hasFDerivAt))
  have he := negativeCutoffCoordinates_inverse_germ s a b κ hb ψ hz
  have hd := hc.congr_of_eventuallyEq he.symm
  exact congrArg (fun D => D v) hd.fderiv

end Smoothability.SpinSpinCCompatibility
