import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic.Linter

/-! Actual cancellation of an oriented finite factor on determinant-form
lines. The maps are linear equivalences of top alternating forms, followed
by ray equivalences. Dimensions alone do not cancel orientation factors. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.OrientationFactorCancellation
open Module
variable {K U : Type*} [AddCommGroup K] [Module ℝ K]
  [AddCommGroup U] [Module ℝ U]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Evaluation on an actual finite basis identifies the top alternating-form
line with the scalar field. Its inverse is the actual basis determinant. -/
def topFormEquiv (b : Basis ι ℝ K) : (K [⋀^ι]→ₗ[ℝ] ℝ) ≃ₗ[ℝ] ℝ where
  toFun f := f b
  invFun r := r • b.det
  left_inv f := (f.eq_smul_basis_det b).symm
  right_inv r := by simp [Basis.det_self]
  map_add' f g := rfl
  map_smul' r f := rfl

/-- The determinant of the actual block basis is the product of the two
actual change-of-basis determinants, including rank-zero factors. -/
theorem det_prod_basis (b c : Basis ι ℝ K) (u v : Basis κ ℝ U) :
    (b.prod u).det (c.prod v) = b.det c * u.det v := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply]
  have hm : (b.prod u).toMatrix (c.prod v) =
      Matrix.fromBlocks (b.toMatrix c) 0 0 (u.toMatrix v) := by
    ext (i | i) (j | j) <;> simp [Basis.toMatrix_apply]
  rw [hm,Matrix.det_fromBlocks_zero₂₁]

/-- Cancel the explicitly supplied volume basis of U on top form lines.
This is an actual linear equivalence, not a dimension comparison. -/
def cancelForm (b : Basis ι ℝ K) (u : Basis κ ℝ U) :
    ((K × U) [⋀^(ι ⊕ κ)]→ₗ[ℝ] ℝ) ≃ₗ[ℝ] (K [⋀^ι]→ₗ[ℝ] ℝ) :=
  (topFormEquiv (b.prod u)).trans (topFormEquiv b).symm

theorem cancelForm_apply (b : Basis ι ℝ K) (u : Basis κ ℝ U)
    (f : (K × U) [⋀^(ι ⊕ κ)]→ₗ[ℝ] ℝ) :
    cancelForm b u f = f (b.prod u) • b.det := rfl

theorem cancelForm_det (b : Basis ι ℝ K) (u : Basis κ ℝ U) :
    cancelForm b u (b.prod u).det = b.det := by
  simp [cancelForm_apply, Basis.det_self]

/-- The retained K basis is an auxiliary choice and cancels exactly on the
underlying determinant-form linear equivalence. -/
theorem cancelForm_independent_left (b c : Basis ι ℝ K) (u : Basis κ ℝ U) :
    cancelForm b u = cancelForm c u := by
  apply LinearEquiv.ext
  intro f
  have hf : f (c.prod u) = f (b.prod u) * b.det c := by
    conv_lhs => rw [f.eq_smul_basis_det (b.prod u)]
    simp [det_prod_basis, Basis.det_self]
  rw [cancelForm_apply,cancelForm_apply,hf,mul_smul]
  exact congrArg (fun g => f (b.prod u) • g) (b.det.eq_smul_basis_det c)

/-- The induced equivalence on actual orientations cancels the supplied
oriented U factor; it includes zero-dimensional retained factors. -/
def cancelOrientation (b : Basis ι ℝ K) (u : Basis κ ℝ U) :
    Orientation ℝ (K × U) (ι ⊕ κ) ≃ Orientation ℝ K ι :=
  Module.Ray.map (cancelForm b u)

theorem cancelOrientation_basis (b : Basis ι ℝ K) (u : Basis κ ℝ U) :
    cancelOrientation b u (b.prod u).orientation = b.orientation := by
  unfold cancelOrientation Basis.orientation
  rw [Module.Ray.map_apply]
  congr 1
  exact cancelForm_det b u

theorem cancelOrientation_neg (b : Basis ι ℝ K) (u : Basis κ ℝ U)
    (o : Orientation ℝ (K × U) (ι ⊕ κ)) :
    cancelOrientation b u (-o) = -cancelOrientation b u o :=
  Module.Ray.map_neg _ _

theorem cancelOrientation_independent_left (b c : Basis ι ℝ K) (u : Basis κ ℝ U) :
    cancelOrientation b u = cancelOrientation c u := by
  unfold cancelOrientation
  rw [cancelForm_independent_left b c u]

/-- Replacing the cancelled basis by a positively oriented basis does not
change the resulting orientation. The positivity proof uses the actual
block determinant identity. -/
theorem cancelOrientation_independent_right (b : Basis ι ℝ K) (u v : Basis κ ℝ U)
    (huv : u.orientation = v.orientation) : cancelOrientation b u = cancelOrientation b v := by
  have hp : 0 < u.det v := (u.orientation_eq_iff_det_pos v).mp huv
  apply Equiv.ext
  intro o
  induction o using Module.Ray.ind with | h f hf =>
  change Module.Ray.map (cancelForm b u) (rayOfNeZero ℝ f hf) =
    Module.Ray.map (cancelForm b v) (rayOfNeZero ℝ f hf)
  rw [Module.Ray.map_apply,Module.Ray.map_apply]
  have he : cancelForm b v f = (u.det v) • cancelForm b u f := by
    rw [cancelForm_apply,cancelForm_apply]
    have ht : f (b.prod v) = (u.det v) * f (b.prod u) := by
      conv_lhs => rw [f.eq_smul_basis_det (b.prod u)]
      simp [det_prod_basis, Basis.det_self, mul_comm]
    rw [ht,mul_smul]
  apply (ray_eq_iff _ _).mpr
  rw [he]
  exact (SameRay.sameRay_pos_smul_left _ hp).symm

section StableComparison
variable {L W : Type*} [AddCommGroup L] [Module ℝ L]
  [AddCommGroup W] [Module ℝ W]
  {ν ω : Type*} [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω]

/-- An actual stable kernel equivalence induces a relative orientation
bijection. Both finite factors are present in the construction: expand by
U, use the actual equivalence, and then cancel the explicitly oriented L.
The index reindexing is displayed rather than inferred from dimensions. -/
def stableOrientationTransfer (b : Basis ι ℝ K) (u : Basis κ ℝ U)
    (l : Basis ν ℝ L) (w : Basis ω ℝ W)
    (e : (K × U) ≃ₗ[ℝ] (L × W)) (j : (ι ⊕ κ) ≃ (ν ⊕ ω)) :
    Orientation ℝ K ι ≃ Orientation ℝ W ω :=
  (((((cancelOrientation b u).symm.trans (Orientation.map (ι ⊕ κ) e)).trans
    (Orientation.reindex ℝ (L × W) j)).trans
      (Orientation.map (ν ⊕ ω) (LinearEquiv.prodComm ℝ L W))).trans
        (Orientation.reindex ℝ (W × L) (Equiv.sumComm ν ω))).trans
          (cancelOrientation w l)

/-- Neither retained-factor basis contributes a choice to the resulting
relative orientation bijection. -/
theorem stableOrientationTransfer_independent_retained
    (b b' : Basis ι ℝ K) (u : Basis κ ℝ U)
    (l : Basis ν ℝ L) (w w' : Basis ω ℝ W)
    (e : (K × U) ≃ₗ[ℝ] (L × W)) (j : (ι ⊕ κ) ≃ (ν ⊕ ω)) :
    stableOrientationTransfer b u l w e j =
      stableOrientationTransfer b' u l w' e j := by
  unfold stableOrientationTransfer
  rw [cancelOrientation_independent_left b b' u,
    cancelOrientation_independent_left w w' l]

/-- Only the supplied orientations of U and L matter; changing their bases
through positive determinants leaves the relative orientation unchanged. -/
theorem stableOrientationTransfer_independent_oriented
    (b : Basis ι ℝ K) (u u' : Basis κ ℝ U)
    (l l' : Basis ν ℝ L) (w : Basis ω ℝ W)
    (e : (K × U) ≃ₗ[ℝ] (L × W)) (j : (ι ⊕ κ) ≃ (ν ⊕ ω))
    (hu : u.orientation = u'.orientation) (hl : l.orientation = l'.orientation) :
    stableOrientationTransfer b u l w e j =
      stableOrientationTransfer b u' l' w e j := by
  unfold stableOrientationTransfer
  rw [cancelOrientation_independent_right b u u' hu,
    cancelOrientation_independent_right w l l' hl]

end StableComparison

end IndexTheory.Index.OrientationFactorCancellation
#lint- only unusedArguments simpNF synTaut
