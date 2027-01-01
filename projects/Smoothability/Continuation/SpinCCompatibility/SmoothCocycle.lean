import Continuation.SpinCCompatibility.ModelCompatibility
import Continuation.SpinCCompatibility.Donor.SpinCBundleCore4
import Smoothability.Topology.TangentFramePrincipalTransition

/-! # The genuine SpinC cocycle of the original smooth frame cover -/

noncomputable section
open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Matrix
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local notation "Q" => TauCeti.realCliffordForm 4 0
local notation "S" => Fin 4 → ℂ
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ

/-- Matrix extraction is continuous and real-linear on the original operator space. -/
def operatorMatrix : (S →L[ℂ] S) →L[ℝ] Mat :=
  (LinearMap.toMatrix'.toLinearMap.comp
    (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap.restrictScalars ℝ

@[simp] theorem operatorMatrix_spin (g : spinGroup Q) :
    operatorMatrix (PositiveCliffordQuaternionic.spinLinearRepresentation g) =
      PositiveCliffordQuaternionic.spinRepresentation g := by
  change LinearMap.toMatrix' (Matrix.toLin' _) = _
  exact Matrix.toLin'.symm_apply_apply _

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Principal transition extended by the identity outside its actual open overlap. -/
def frameSpinTransitionTotal (a b x : M) : spinGroup Q := by
  classical
  exact if hx : x ∈ c.cover a ⊓ c.cover b then c.frameSpinTransition a b ⟨x, hx⟩ else 1

theorem frameSpinTransitionTotal_on (a b x : M) (hx : x ∈ c.cover a ⊓ c.cover b) :
    frameSpinTransitionTotal c a b x = c.frameSpinTransition a b ⟨x, hx⟩ :=
  by
    classical
    exact dite_eq_left hx

theorem frameSpinTransitionTotal_self (a x : M) (hx : x ∈ c.cover a) :
    frameSpinTransitionTotal c a a x = 1 := by
  rw [frameSpinTransitionTotal_on c a a x ⟨hx, hx⟩]
  change (id (α := spinGroup Q) (c.localSection a ⟨x, hx⟩).2)⁻¹ *
    id (α := spinGroup Q) (c.localSection a ⟨x, hx⟩).2 = 1
  exact inv_mul_cancel _

theorem frameSpinTransitionTotal_comp (a b d x : M)
    (ha : x ∈ c.cover a) (hb : x ∈ c.cover b) (hd : x ∈ c.cover d) :
    frameSpinTransitionTotal c b d x * frameSpinTransitionTotal c a b x =
      frameSpinTransitionTotal c a d x := by
  rw [frameSpinTransitionTotal_on c b d x ⟨hb, hd⟩,
    frameSpinTransitionTotal_on c a b x ⟨ha, hb⟩,
    frameSpinTransitionTotal_on c a d x ⟨ha, hd⟩]
  change ((id (α := spinGroup Q) (c.localSection d ⟨x, hd⟩).2)⁻¹ *
    id (α := spinGroup Q) (c.localSection b ⟨x, hb⟩).2) *
    ((id (α := spinGroup Q) (c.localSection b ⟨x, hb⟩).2)⁻¹ *
      id (α := spinGroup Q) (c.localSection a ⟨x, ha⟩).2) =
    (id (α := spinGroup Q) (c.localSection d ⟨x, hd⟩).2)⁻¹ *
      id (α := spinGroup Q) (c.localSection a ⟨x, ha⟩).2
  simp only [mul_assoc, mul_inv_cancel_left]

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness is derived from the original represented section transitions. -/
theorem contMDiffOn_spinCTransition_matrix (a b : M) :
    ContMDiffOn I 𝓘(ℝ, Mat) ∞
      (fun x => (Spin4.spinCMatrixRepresentation
        (spinToSpinC (frameSpinTransitionTotal c a b x)) : Mat))
      ((c.cover a : Set M) ∩ c.cover b) := by
  have h := operatorMatrix.contMDiff.comp (c.contMDiff_spinorTransition a b)
  have h' : ContMDiff I 𝓘(ℝ, Mat) ∞
      (fun x : ↥(c.cover a ⊓ c.cover b) =>
        (Spin4.spinCMatrixRepresentation
          (spinToSpinC (frameSpinTransitionTotal c a b x.val)) : Mat)) := by
    apply h.congr
    intro x
    rw [spinC_representation_eq, frameSpinTransitionTotal_on c a b x.val x.property]
    change PositiveCliffordQuaternionic.spinRepresentation _ = operatorMatrix
      (PositiveCliffordQuaternionic.spinLinearRepresentation _)
    rw [operatorMatrix_spin]
    rfl
  intro x hx
  exact ((contMDiffAt_subtype_iff (I := I) (I' := 𝓘(ℝ, Mat))
    (U := c.cover a ⊓ c.cover b) (x := ⟨x, hx⟩)
    (f := fun y => (Spin4.spinCMatrixRepresentation
      (spinToSpinC (frameSpinTransitionTotal c a b y)) : Mat))).mp
        (h' ⟨x, hx⟩)).contMDiffWithinAt

/-- The donor's exact genuine smooth cocycle, constructed from an actual tangent Spin lift. -/
def spinCCocycle : Spin4.SpinCCocycle4 I M M where
  baseSet a := c.cover a
  isOpen_baseSet a := (c.cover a).isOpen
  indexAt := id
  mem_baseSet_at := c.mem_cover
  transition a b x := spinToSpinC (frameSpinTransitionTotal c a b x)
  transition_self a x hx := by rw [frameSpinTransitionTotal_self c a x hx, map_one]
  transition_comp a b d x hx := by
    rw [← map_mul, frameSpinTransitionTotal_comp c a b d x hx.1.1 hx.1.2 hx.2]
  contMDiffOn_matrix := contMDiffOn_spinCTransition_matrix c

/-- The constructed determinant transition is identically one, including the total extension. -/
theorem spinCCocycle_determinant (a b x : M) :
    Spin4.spinCDeterminant ((spinCCocycle c).transition a b x) = 1 :=
  spinToSpinC_determinant _

/-- The selected chart index is the original point, as in the accepted smooth spinor atlas. -/
theorem spinCCocycle_indexAt (x : M) : (spinCCocycle c).indexAt x = x := rfl

end Smoothability.SpinSpinCCompatibility
