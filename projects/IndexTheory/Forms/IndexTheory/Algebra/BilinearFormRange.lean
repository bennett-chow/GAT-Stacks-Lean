import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.BilinearForm.Properties

noncomputable section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {R U V : Type*} [CommRing R] [AddCommGroup U] [AddCommGroup V]
  [Module R U] [Module R V] (B : BilinForm R U) (j : U →ₗ[R] V)

def descendRange (hL : j.ker ≤ B.ker) (hR : j.ker ≤ (LinearMap.flip B).ker) :
    BilinForm R j.range :=
  congr j.quotKerEquivRange (B.liftQ₂ j.ker j.ker hL hR)

@[simp]
theorem descendRange_rangeRestrict (hL : j.ker ≤ B.ker) (hR : j.ker ≤ (LinearMap.flip B).ker)
    (x y : U) :
    descendRange B j hL hR (j.rangeRestrict x) (j.rangeRestrict y) = B x y := by
  change B.liftQ₂ j.ker j.ker hL hR
    (j.quotKerEquivRange.symm (j.rangeRestrict x))
    (j.quotKerEquivRange.symm (j.rangeRestrict y)) = B x y
  have hx : j.quotKerEquivRange.symm (j.rangeRestrict x) = j.ker.mkQ x :=
    j.quotKerEquivRange_symm_apply_image x (j.rangeRestrict x).property
  have hy : j.quotKerEquivRange.symm (j.rangeRestrict y) = j.ker.mkQ y :=
    j.quotKerEquivRange_symm_apply_image y (j.rangeRestrict y).property
  rw [hx, hy]
  rfl

theorem descendRange_unique (hL : j.ker ≤ B.ker) (hR : j.ker ≤ (LinearMap.flip B).ker)
    (C : BilinForm R j.range)
    (hC : ∀ x y, C (j.rangeRestrict x) (j.rangeRestrict y) = B x y) :
    C = descendRange B j hL hR := by
  ext ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  exact (hC x y).trans (descendRange_rangeRestrict B j hL hR x y).symm

theorem descendRange_isSymm (hL : j.ker ≤ B.ker) (hR : j.ker ≤ (LinearMap.flip B).ker)
    (hB : B.IsSymm) : (descendRange B j hL hR).IsSymm := by
  constructor
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  exact (descendRange_rangeRestrict B j hL hR x y).trans
    ((hB.eq x y).trans (descendRange_rangeRestrict B j hL hR y x).symm)

theorem descendRange_nondegenerate (hL : B.ker = j.ker)
    (hR : (LinearMap.flip B).ker = j.ker) :
    (descendRange B j hL.ge hR.ge).Nondegenerate := by
  constructor
  · rintro ⟨_, x, rfl⟩ hx
    apply Subtype.ext
    change j x = 0
    apply LinearMap.mem_ker.mp
    rw [← hL]
    apply LinearMap.mem_ker.mpr
    ext y
    exact (descendRange_rangeRestrict B j hL.ge hR.ge x y).symm.trans
      (hx (j.rangeRestrict y))
  · rintro ⟨_, x, rfl⟩ hx
    apply Subtype.ext
    change j x = 0
    apply LinearMap.mem_ker.mp
    rw [← hR]
    apply LinearMap.mem_ker.mpr
    ext y
    exact (descendRange_rangeRestrict B j hL.ge hR.ge y x).symm.trans
      (hx (j.rangeRestrict y))

end LinearMap.BilinForm
