import Continuation.SpinCCompatibility.NativeDiracCompatibility
import Smoothability.Topology.ComplexNativeSection

/-! # Equivalence of the actual smooth chiral section modules -/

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

local instance SmoothSectionCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance SmoothSectionCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance SmoothSectionCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance SmoothSectionCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance SmoothSectionCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance SmoothSectionCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance SmoothSectionCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance SmoothSectionCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance SmoothSectionCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance SmoothSectionCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance SmoothSectionCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance SmoothSectionCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance SmoothSectionCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance SmoothSectionCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance SmoothSectionCompatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


/-- The actual positive smooth section module maps to the donor's original smooth section module. -/
def positiveSmoothSectionEquiv :
    ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber ≃ₗ[ℂ]
      ContMDiffSection I Spin4.positiveSpinors ∞
        (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber where
  toFun ψ := ⟨fun x => positiveFiberEquiv s x (ψ x),
    (contMDiff_positiveBundleMap s).comp ψ.contMDiff⟩
  invFun ψ := ⟨fun x => (positiveFiberEquiv s x).symm (ψ x),
    (contMDiff_positiveBundleMapInv s).comp ψ.contMDiff⟩
  left_inv ψ := by
    apply ContMDiffSection.ext
    intro x
    exact (positiveFiberEquiv s x).symm_apply_apply (ψ x)
  right_inv ψ := by
    apply ContMDiffSection.ext
    intro x
    exact (positiveFiberEquiv s x).apply_symm_apply (ψ x)
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    intro x
    exact (positiveFiberEquiv s x).map_add (ψ x) (φ x)
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    intro x
    exact (positiveFiberEquiv s x).map_smul z (ψ x)

@[simp] theorem positiveSmoothSectionEquiv_apply
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) (x : M) :
    positiveSmoothSectionEquiv s ψ x = positiveFiberEquiv s x (ψ x) := rfl

@[simp] theorem positiveSmoothSectionEquiv_symm_apply
    (ψ : ContMDiffSection I Spin4.positiveSpinors ∞
      (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber) (x : M) :
    (positiveSmoothSectionEquiv s).symm ψ x = (positiveFiberEquiv s x).symm (ψ x) := rfl

/-- The actual negative smooth section module maps to the donor's original smooth section module. -/
def negativeSmoothSectionEquiv :
    ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber ≃ₗ[ℂ]
      ContMDiffSection I Spin4.negativeSpinors ∞
        (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber where
  toFun ψ := ⟨fun x => negativeFiberEquiv s x (ψ x),
    (contMDiff_negativeBundleMap s).comp ψ.contMDiff⟩
  invFun ψ := ⟨fun x => (negativeFiberEquiv s x).symm (ψ x),
    (contMDiff_negativeBundleMapInv s).comp ψ.contMDiff⟩
  left_inv ψ := by
    apply ContMDiffSection.ext
    intro x
    exact (negativeFiberEquiv s x).symm_apply_apply (ψ x)
  right_inv ψ := by
    apply ContMDiffSection.ext
    intro x
    exact (negativeFiberEquiv s x).apply_symm_apply (ψ x)
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    intro x
    exact (negativeFiberEquiv s x).map_add (ψ x) (φ x)
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    intro x
    exact (negativeFiberEquiv s x).map_smul z (ψ x)

@[simp] theorem negativeSmoothSectionEquiv_apply
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) (x : M) :
    negativeSmoothSectionEquiv s ψ x = negativeFiberEquiv s x (ψ x) := rfl

@[simp] theorem negativeSmoothSectionEquiv_symm_apply
    (ψ : ContMDiffSection I Spin4.negativeSpinors ∞
      (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber) (x : M) :
    (negativeSmoothSectionEquiv s).symm ψ x = (negativeFiberEquiv s x).symm (ψ x) := rfl

end Smoothability.SpinSpinCCompatibility
