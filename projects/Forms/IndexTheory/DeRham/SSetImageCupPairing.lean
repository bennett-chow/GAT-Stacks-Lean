import IndexTheory.Algebra.BilinearFormRange
import IndexTheory.DeRham.SSetRelativeKronecker
import IndexTheory.DeRham.SSetRelativeCupExact
import IndexTheory.DeRham.SSetRelativeCupCommTwo

noncomputable section

open CategoryTheory

namespace IndexTheory.DeRham

universe u

variable (P : SSetPair.{u}) (k : ℕ)
  (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (2 * k))

def ssetRelativeCupPairing : LinearMap.BilinForm ℝ (ssetRelativeCohomology P k) :=
  ((ssetRelativeCohomologyCup P k k (2 * k) (by omega)).compl₂
    (ssetRelativeToAbsoluteCohomology P k)).compr₂
      ((LinearMap.applyₗ (R := ℝ) (M₂ := ℝ) c).comp (ssetRelativeKroneckerPairing P (2 * k)))

@[simp]
theorem ssetRelativeCupPairing_apply (x y : ssetRelativeCohomology P k) :
    ssetRelativeCupPairing P k c x y =
      ssetRelativeKroneckerPairing P (2 * k)
        (ssetRelativeCohomologyCup P k k (2 * k) (by omega) x
          (ssetRelativeToAbsoluteCohomology P k y)) c := rfl

private theorem toAbsolute_ker_le_cupPairing_ker :
    (ssetRelativeToAbsoluteCohomology P k).ker ≤ (ssetRelativeCupPairing P k c).ker := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  ext y
  simp only [ssetRelativeCupPairing_apply,
    ssetRelativeCohomologyCup_eq_zero_of_toAbsolute_eq_zero_left P k k (2 * k) (by omega)
      x (LinearMap.mem_ker.mp hx) y, map_zero, LinearMap.zero_apply]

private theorem toAbsolute_ker_le_cupPairing_flip_ker :
    (ssetRelativeToAbsoluteCohomology P k).ker ≤
      (LinearMap.flip (ssetRelativeCupPairing P k c)).ker := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  ext y
  change ssetRelativeCupPairing P k c y x = 0
  simp only [ssetRelativeCupPairing_apply,
    ssetRelativeCohomologyCup_eq_zero_of_toAbsolute_eq_zero_right P k k (2 * k) (by omega)
      y x (LinearMap.mem_ker.mp hx), map_zero, LinearMap.zero_apply]

def ssetImageCupPairing :
    LinearMap.BilinForm ℝ (ssetRelativeToAbsoluteCohomology P k).range :=
  (ssetRelativeCupPairing P k c).descendRange (ssetRelativeToAbsoluteCohomology P k)
    (toAbsolute_ker_le_cupPairing_ker P k c) (toAbsolute_ker_le_cupPairing_flip_ker P k c)

@[simp]
theorem ssetImageCupPairing_rangeRestrict (x y : ssetRelativeCohomology P k) :
    ssetImageCupPairing P k c ((ssetRelativeToAbsoluteCohomology P k).rangeRestrict x)
      ((ssetRelativeToAbsoluteCohomology P k).rangeRestrict y) =
      ssetRelativeKroneckerPairing P (2 * k)
        (ssetRelativeCohomologyCup P k k (2 * k) (by omega) x
          (ssetRelativeToAbsoluteCohomology P k y)) c :=
  LinearMap.BilinForm.descendRange_rangeRestrict _ _ _ _ x y

theorem ssetImageCupPairing_unique
    (B : LinearMap.BilinForm ℝ (ssetRelativeToAbsoluteCohomology P k).range)
    (hB : ∀ x y, B ((ssetRelativeToAbsoluteCohomology P k).rangeRestrict x)
      ((ssetRelativeToAbsoluteCohomology P k).rangeRestrict y) =
      ssetRelativeKroneckerPairing P (2 * k)
        (ssetRelativeCohomologyCup P k k (2 * k) (by omega) x
          (ssetRelativeToAbsoluteCohomology P k y)) c) :
    B = ssetImageCupPairing P k c :=
  LinearMap.BilinForm.descendRange_unique _ _ _ _ B hB

theorem ssetRelativeCupPairing_isSymm_two
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) 4) :
    (ssetRelativeCupPairing P 2 c).IsSymm := by
  constructor
  intro x y
  rw [ssetRelativeCupPairing_apply, ssetRelativeCupPairing_apply]
  exact congrArg (fun α => ssetRelativeKroneckerPairing P 4 α c)
    (ssetRelativeCohomologyCup_comm_two P x y)

theorem ssetImageCupPairing_isSymm_two
    (c : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) 4) :
    (ssetImageCupPairing P 2 c).IsSymm :=
  LinearMap.BilinForm.descendRange_isSymm _ _ _ _ (ssetRelativeCupPairing_isSymm_two P c)

end IndexTheory.DeRham
