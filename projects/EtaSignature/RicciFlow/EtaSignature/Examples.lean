/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.LensEta
import RicciFlow.NumberTheory.DedekindSum.Values

/-!
# Spectral lens-space calibrations

All left-hand sides are the independently defined real spectral invariants of
the actual quotient round metric and orientation. The arithmetic values come
from kernel-checked rational sums. Modulus one gives the trivial action on the
sphere; modulus two and weight one gives the antipodal quotient. The `L(7,2)`
action has unequal rotation weights and supplies a genuinely general SO(4)
calibration outside the two individual SU(2) factors.
-/

noncomputable section

open IndexTheory

namespace RicciFlow.EtaSignature

/-- The even signature kernel has dimension one for every lens quotient. -/
theorem kernelDimEven_lens (p : ℕ) [NeZero p] (q : ZMod p) (hq : IsUnit q) :
    kernelDimEven
        (orientedOrthogonalSphereRoundMetric (lensAction p q)
          (det_lensAction p q) (lensAction_free p q hq))
        (orthogonalSphereQuotientManifold (lensAction p q)
          (det_lensAction p q) (lensAction_free p q hq)).orientation = 1 :=
  kernelDimEven_orthogonalSphereQuotient _ _ _

/-- The weight two residue modulo seven is invertible. -/
theorem isUnit_two_zmod_seven : IsUnit (2 : ZMod 7) :=
  (ZMod.isUnit_iff_coprime 2 7).2 (by decide)

/-- The trivial-action sphere: the real unreduced spectral invariant. -/
theorem etaEvenReal_sphere :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 1 1)
          (det_lensAction 1 1) (lensAction_free 1 1 isUnit_one))
        (orthogonalSphereQuotientManifold (lensAction 1 1)
          (det_lensAction 1 1) (lensAction_free 1 1 isUnit_one)).orientation =
      0 := by
  have h := etaEvenReal_lens_eq_dedekindSum 1 1 isUnit_one
  norm_num at h
  exact h

/-- The trivial-action sphere: the real reduced spectral invariant. -/
theorem reducedEtaEvenReal_sphere :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 1 1)
          (det_lensAction 1 1) (lensAction_free 1 1 isUnit_one))
        (orthogonalSphereQuotientManifold (lensAction 1 1)
          (det_lensAction 1 1) (lensAction_free 1 1 isUnit_one)).orientation =
      1 / 2 := by
  have h := reducedEtaEvenReal_lens_eq_dedekindSum 1 1 isUnit_one
  norm_num at h
  exact h

/-- The antipodal quotient: the real unreduced spectral invariant. -/
theorem etaEvenReal_realProjectiveThree :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 2 1)
          (det_lensAction 2 1) (lensAction_free 2 1 isUnit_one))
        (orthogonalSphereQuotientManifold (lensAction 2 1)
          (det_lensAction 2 1) (lensAction_free 2 1 isUnit_one)).orientation =
      0 := by
  have h := etaEvenReal_lens_eq_dedekindSum 1 2 isUnit_one
  norm_num at h
  exact h

/-- The antipodal quotient: the real reduced spectral invariant. -/
theorem reducedEtaEvenReal_realProjectiveThree :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 2 1)
          (det_lensAction 2 1) (lensAction_free 2 1 isUnit_one))
        (orthogonalSphereQuotientManifold (lensAction 2 1)
          (det_lensAction 2 1) (lensAction_free 2 1 isUnit_one)).orientation =
      1 / 2 := by
  have h := reducedEtaEvenReal_lens_eq_dedekindSum 1 2 isUnit_one
  norm_num at h
  exact h

/-- The standard oriented L(3,1) quotient: the real unreduced spectral invariant. -/
theorem etaEvenReal_lens_three_one :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 3 1)
          (det_lensAction 3 1) (lensAction_free 3 1 isUnit_one))
        (orthogonalSphereQuotientManifold (lensAction 3 1)
          (det_lensAction 3 1) (lensAction_free 3 1 isUnit_one)).orientation =
      -(2 / 9) := by
  have h := etaEvenReal_lens_eq_dedekindSum 1 3 isUnit_one
  norm_num [DedekindSum.dedekindSumRat_one_three] at h
  exact h

/-- The standard oriented L(3,1) quotient: the real reduced spectral invariant. -/
theorem reducedEtaEvenReal_lens_three_one :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 3 1)
          (det_lensAction 3 1) (lensAction_free 3 1 isUnit_one))
        (orthogonalSphereQuotientManifold (lensAction 3 1)
          (det_lensAction 3 1) (lensAction_free 3 1 isUnit_one)).orientation =
      7 / 18 := by
  have h := reducedEtaEvenReal_lens_eq_dedekindSum 1 3 isUnit_one
  norm_num [DedekindSum.dedekindSumRat_one_three] at h
  exact h

/-- The reversed L(3,1) quotient: the real unreduced spectral invariant. -/
theorem etaEvenReal_lens_three_one_opposite :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 3 1)
          (det_lensAction 3 1) (lensAction_free 3 1 isUnit_one))
        (orthogonalSphereQuotientManifold (lensAction 3 1)
          (det_lensAction 3 1) (lensAction_free 3 1 isUnit_one)).orientation.opposite =
      2 / 9 := by
  have h := etaEvenReal_lens_opposite_eq_dedekindSum 1 3 isUnit_one
  norm_num [DedekindSum.dedekindSumRat_one_three] at h
  exact h

/-- The reversed L(3,1) quotient: the real reduced spectral invariant. -/
theorem reducedEtaEvenReal_lens_three_one_opposite :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 3 1)
          (det_lensAction 3 1) (lensAction_free 3 1 isUnit_one))
        (orthogonalSphereQuotientManifold (lensAction 3 1)
          (det_lensAction 3 1) (lensAction_free 3 1 isUnit_one)).orientation.opposite =
      11 / 18 := by
  have h := reducedEtaEvenReal_lens_opposite_eq_dedekindSum 1 3 isUnit_one
  norm_num [DedekindSum.dedekindSumRat_one_three] at h
  exact h

/-- The standard oriented L(7,2) quotient: the real unreduced spectral invariant. -/
theorem etaEvenReal_lens_seven_two :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 7 2)
          (det_lensAction 7 2) (lensAction_free 7 2 isUnit_two_zmod_seven))
        (orthogonalSphereQuotientManifold (lensAction 7 2)
          (det_lensAction 7 2) (lensAction_free 7 2 isUnit_two_zmod_seven)).orientation =
      -(2 / 7) := by
  have h := etaEvenReal_lens_eq_dedekindSum 2 7 isUnit_two_zmod_seven
  norm_num [DedekindSum.dedekindSumRat_two_seven] at h
  exact h

/-- The standard oriented L(7,2) quotient: the real reduced spectral invariant. -/
theorem reducedEtaEvenReal_lens_seven_two :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 7 2)
          (det_lensAction 7 2) (lensAction_free 7 2 isUnit_two_zmod_seven))
        (orthogonalSphereQuotientManifold (lensAction 7 2)
          (det_lensAction 7 2) (lensAction_free 7 2 isUnit_two_zmod_seven)).orientation =
      5 / 14 := by
  have h := reducedEtaEvenReal_lens_eq_dedekindSum 2 7 isUnit_two_zmod_seven
  norm_num [DedekindSum.dedekindSumRat_two_seven] at h
  exact h

/-- The reversed L(7,2) quotient: the real unreduced spectral invariant. -/
theorem etaEvenReal_lens_seven_two_opposite :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 7 2)
          (det_lensAction 7 2) (lensAction_free 7 2 isUnit_two_zmod_seven))
        (orthogonalSphereQuotientManifold (lensAction 7 2)
          (det_lensAction 7 2) (lensAction_free 7 2 isUnit_two_zmod_seven)).orientation.opposite =
      2 / 7 := by
  have h := etaEvenReal_lens_opposite_eq_dedekindSum 2 7 isUnit_two_zmod_seven
  norm_num [DedekindSum.dedekindSumRat_two_seven] at h
  exact h

/-- The reversed L(7,2) quotient: the real reduced spectral invariant. -/
theorem reducedEtaEvenReal_lens_seven_two_opposite :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction 7 2)
          (det_lensAction 7 2) (lensAction_free 7 2 isUnit_two_zmod_seven))
        (orthogonalSphereQuotientManifold (lensAction 7 2)
          (det_lensAction 7 2) (lensAction_free 7 2 isUnit_two_zmod_seven)).orientation.opposite =
      9 / 14 := by
  have h := reducedEtaEvenReal_lens_opposite_eq_dedekindSum 2 7 isUnit_two_zmod_seven
  norm_num [DedekindSum.dedekindSumRat_two_seven] at h
  exact h

end RicciFlow.EtaSignature
