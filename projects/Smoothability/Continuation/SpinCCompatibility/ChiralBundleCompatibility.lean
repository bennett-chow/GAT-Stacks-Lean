import Continuation.SpinCCompatibility.SmoothCocycle
import Smoothability.Topology.TangentSmoothSpinorMaps

/-! # Equivalences of the actual chiral bundles in their original smooth charts -/

noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility

open PositiveCliffordQuaternionic
local notation "Q" => TauCeti.realCliffordForm 4 0
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r
local notation "D(" r ")" => Module.End.eigenspace Spin4.fiberChirality r

/-- The full representation comparison restricts to the actual positive eigenspaces. -/
theorem positiveModel_spin_action (g : spinGroup Q) (ψ : E(1)) :
    Spin4.spinCPositiveEquiv (spinToSpinC g) (chiralModelEquiv 1 ψ) =
      chiralModelEquiv 1 (spinEigenspaceRepresentation 1 g ψ) := by
  apply Subtype.ext
  exact model_spin_action g ψ

/-- The same comparison preserves the actual negative eigenspaces. -/
theorem negativeModel_spin_action (g : spinGroup Q) (ψ : E(-1)) :
    Spin4.spinCNegativeEquiv (spinToSpinC g) (chiralModelEquiv (-1) ψ) =
      chiralModelEquiv (-1) (spinEigenspaceRepresentation (-1) g ψ) := by
  apply Subtype.ext
  exact model_spin_action g ψ

private theorem eigenspace_action_cancel (r : ℂ) (g h : spinGroup Q) (ψ : E(r)) :
    spinEigenspaceRepresentation r (g * h)
      (spinEigenspaceRepresentation r h⁻¹ ψ) = spinEigenspaceRepresentation r g ψ := by
  change (spinEigenspaceRepresentation r (g * h) *
    spinEigenspaceRepresentation r h⁻¹) ψ = _
  rw [← map_mul, mul_inv_cancel_right]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance ChiralBundleCompatibility_local_1
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance ChiralBundleCompatibility_local_2
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance ChiralBundleCompatibility_local_3
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance ChiralBundleCompatibility_local_4
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance ChiralBundleCompatibility_local_5
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r

/-- The existing chiral section chart, on the unchanged original total space. -/
def originalChiralChart (r : ℂ) (a : M) :
    Trivialization E(r) (π E(r) (s.chiralSpinorCore r).Fiber) :=
  trivializationAt E(r) (s.chiralSpinorCore r).Fiber a

local instance ChiralBundleCompatibility_local_6
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance

theorem originalChiralChart_baseSet (r : ℂ) (a : M) :
    (originalChiralChart s r a).baseSet = (s.smoothFrameLiftCover.cover a : Set M) := rfl

/-- Complex linear coordinates in the actual original chiral chart. -/
def originalChiralCoordinates (r : ℂ) (a x : M) :
    (s.chiralSpinorCore r).Fiber x →L[ℂ] E(r) :=
  (originalChiralChart s r a).continuousLinearMapAt ℂ x

/-- Coordinates use the genuine inverse principal section action. -/
theorem originalChiralCoordinates_apply (r : ℂ) (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : (s.chiralSpinorCore r).Fiber x) :
    originalChiralCoordinates s r a x ψ = spinEigenspaceRepresentation r
      ((id (α := spinGroup Q) (s.smoothFrameLiftCover.localSection a ⟨x, hx⟩).2)⁻¹) ψ := by
  rw [originalChiralCoordinates,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
      (originalChiralChart s r a) hx]
  exact congrArg Prod.snd (cechRepresentationTrivializationOfSection_apply
    s.cover s.spinTransitions s.spinCocycle s.isCover (spinEigenspaceRepresentation r)
    (s.smoothFrameLiftCover.cover a) (s.smoothFrameLiftCover.localSection a)
    (s.smoothFrameLiftCover.localSection_proj a) ⟨x, ψ⟩ hx)

/-- The original fiber, in its selected smooth chart, is exactly the donor eigenspace. -/
def chiralFiberEquiv (r : ℂ) (x : M) : (s.chiralSpinorCore r).Fiber x ≃L[ℂ] D(r) :=
  ((originalChiralChart s r x).continuousLinearEquivAt ℂ x
    (s.smoothFrameLiftCover.mem_cover x)).trans (chiralModelEquiv r).toContinuousLinearEquiv

theorem chiralFiberEquiv_apply (r : ℂ) (x : M) (ψ : (s.chiralSpinorCore r).Fiber x) :
    chiralFiberEquiv s r x ψ = chiralModelEquiv r (originalChiralCoordinates s r x x ψ) := by
  change chiralModelEquiv r
    ((originalChiralChart s r x).continuousLinearEquivAt ℂ x
      (s.smoothFrameLiftCover.mem_cover x) ψ) = _
  exact congrArg (chiralModelEquiv r) (congrFun
    (Bundle.Trivialization.coe_continuousLinearEquivAt_eq (R := ℂ)
      (originalChiralChart s r x) (s.smoothFrameLiftCover.mem_cover x)) ψ)

/-- Actual positive fibers are identified by their original section coordinates. -/
def positiveFiberEquiv (x : M) : (s.chiralSpinorCore 1).Fiber x ≃L[ℂ]
    (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber x := chiralFiberEquiv s 1 x

/-- The negative fiber equivalence uses the same principal section. -/
def negativeFiberEquiv (x : M) : (s.chiralSpinorCore (-1)).Fiber x ≃L[ℂ]
    (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber x := chiralFiberEquiv s (-1) x

/-- In every original chart, the positive fiber map is the same constant model equivalence. -/
theorem positiveFiberEquiv_coordinates (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : (s.chiralSpinorCore 1).Fiber x) :
    ((spinCCocycle s.smoothFrameLiftCover).positiveCore.localTriv a
      ⟨x, positiveFiberEquiv s x ψ⟩).2 =
      chiralModelEquiv 1 (originalChiralCoordinates s 1 a x ψ) := by
  change Spin4.spinCPositiveEquiv
    (spinToSpinC (frameSpinTransitionTotal s.smoothFrameLiftCover x a x))
    (chiralFiberEquiv s 1 x ψ) = _
  rw [chiralFiberEquiv_apply, positiveModel_spin_action,
    frameSpinTransitionTotal_on s.smoothFrameLiftCover x a x
      ⟨s.smoothFrameLiftCover.mem_cover x, hx⟩,
    originalChiralCoordinates_apply s 1 x x (s.smoothFrameLiftCover.mem_cover x),
    originalChiralCoordinates_apply s 1 a x hx]
  congr 1
  change spinEigenspaceRepresentation 1
    ((id (α := spinGroup Q) (s.smoothFrameLiftCover.localSection a ⟨x, hx⟩).2)⁻¹ *
      id (α := spinGroup Q)
        (s.smoothFrameLiftCover.localSection x ⟨x, s.smoothFrameLiftCover.mem_cover x⟩).2)
    (spinEigenspaceRepresentation 1
      ((id (α := spinGroup Q)
        (s.smoothFrameLiftCover.localSection x ⟨x, s.smoothFrameLiftCover.mem_cover x⟩).2)⁻¹) ψ) = _
  exact eigenspace_action_cancel 1
    ((id (α := spinGroup Q) (s.smoothFrameLiftCover.localSection a ⟨x, hx⟩).2)⁻¹)
    (id (α := spinGroup Q)
      (s.smoothFrameLiftCover.localSection x ⟨x, s.smoothFrameLiftCover.mem_cover x⟩).2) ψ

/-- Negative coordinates obey the same genuine transition comparison. -/
theorem negativeFiberEquiv_coordinates (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : (s.chiralSpinorCore (-1)).Fiber x) :
    ((spinCCocycle s.smoothFrameLiftCover).negativeCore.localTriv a
      ⟨x, negativeFiberEquiv s x ψ⟩).2 =
      chiralModelEquiv (-1) (originalChiralCoordinates s (-1) a x ψ) := by
  change Spin4.spinCNegativeEquiv
    (spinToSpinC (frameSpinTransitionTotal s.smoothFrameLiftCover x a x))
    (chiralFiberEquiv s (-1) x ψ) = _
  rw [chiralFiberEquiv_apply, negativeModel_spin_action,
    frameSpinTransitionTotal_on s.smoothFrameLiftCover x a x
      ⟨s.smoothFrameLiftCover.mem_cover x, hx⟩,
    originalChiralCoordinates_apply s (-1) x x (s.smoothFrameLiftCover.mem_cover x),
    originalChiralCoordinates_apply s (-1) a x hx]
  congr 1
  change spinEigenspaceRepresentation (-1)
    ((id (α := spinGroup Q) (s.smoothFrameLiftCover.localSection a ⟨x, hx⟩).2)⁻¹ *
      id (α := spinGroup Q)
        (s.smoothFrameLiftCover.localSection x ⟨x, s.smoothFrameLiftCover.mem_cover x⟩).2)
    (spinEigenspaceRepresentation (-1)
      ((id (α := spinGroup Q)
        (s.smoothFrameLiftCover.localSection x ⟨x, s.smoothFrameLiftCover.mem_cover x⟩).2)⁻¹) ψ) = _
  exact eigenspace_action_cancel (-1)
    ((id (α := spinGroup Q) (s.smoothFrameLiftCover.localSection a ⟨x, hx⟩).2)⁻¹)
    (id (α := spinGroup Q)
      (s.smoothFrameLiftCover.localSection x ⟨x, s.smoothFrameLiftCover.mem_cover x⟩).2) ψ

end Smoothability.SpinSpinCCompatibility
