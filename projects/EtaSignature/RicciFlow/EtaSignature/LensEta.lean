/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.RealAdapters
import RicciFlow.EtaSignature.LensDedekind

/-!
# The spectral signature eta invariant of lens spaces

The quotient is formed from the actual action on the ordered complex coordinate
planes of `EuclideanSpace ℝ (Fin 4)`. Its metric and orientation are the descended
round metric and outward sphere orientation supplied by `IndexTheory`.

The main equality relates the independently defined spectral invariant to the
computable rational Dedekind sum. It combines the general SO(4) spectral theorem,
the matrix of the lens action and the finite Fourier identity. Modulus one is
included; modulus zero is excluded by `NeZero p`.
-/

noncomputable section

open IndexTheory SphericalCotangentDefect

namespace RicciFlow.EtaSignature

/-- The real unreduced spectral eta invariant of the oriented lens quotient is `-4s(q,p)`. -/
theorem etaEvenReal_lens_eq_dedekindSum (q : ℤ) (p : ℕ) [NeZero p]
    (hq : IsUnit (q : ZMod p)) :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction p q)
          (det_lensAction p q) (lensAction_free p q hq))
        (orthogonalSphereQuotientManifold (lensAction p q)
          (det_lensAction p q) (lensAction_free p q hq)).orientation =
      -4 * (DedekindSum.dedekindSumRat q p : ℝ) := by
  rw [etaEvenReal_eq_cotangentDefect, cotangentDefect_lensAction p q hq,
    lensCotangentSum_eq_dedekindSum q p hq]

/-- The real reduced lens invariant includes its one-dimensional even kernel. -/
theorem reducedEtaEvenReal_lens_eq_dedekindSum (q : ℤ) (p : ℕ) [NeZero p]
    (hq : IsUnit (q : ZMod p)) :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction p q)
          (det_lensAction p q) (lensAction_free p q hq))
        (orthogonalSphereQuotientManifold (lensAction p q)
          (det_lensAction p q) (lensAction_free p q hq)).orientation =
      (1 - 4 * (DedekindSum.dedekindSumRat q p : ℝ)) / 2 := by
  rw [reducedEtaEvenReal_eq_cotangentDefect, cotangentDefect_lensAction p q hq,
    lensCotangentSum_eq_dedekindSum q p hq]
  ring

/-- Reversing the actual lens quotient orientation gives `+4s(q,p)`. -/
theorem etaEvenReal_lens_opposite_eq_dedekindSum (q : ℤ) (p : ℕ) [NeZero p]
    (hq : IsUnit (q : ZMod p)) :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction p q)
          (det_lensAction p q) (lensAction_free p q hq))
        (orthogonalSphereQuotientManifold (lensAction p q)
          (det_lensAction p q) (lensAction_free p q hq)).orientation.opposite =
      4 * (DedekindSum.dedekindSumRat q p : ℝ) := by
  rw [etaEvenReal_opposite_eq_neg_cotangentDefect, cotangentDefect_lensAction p q hq,
    lensCotangentSum_eq_dedekindSum q p hq]
  ring

/-- The reversed reduced lens invariant is `(1+4s(q,p))/2`, as a real number. -/
theorem reducedEtaEvenReal_lens_opposite_eq_dedekindSum (q : ℤ) (p : ℕ) [NeZero p]
    (hq : IsUnit (q : ZMod p)) :
    reducedEtaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction p q)
          (det_lensAction p q) (lensAction_free p q hq))
        (orthogonalSphereQuotientManifold (lensAction p q)
          (det_lensAction p q) (lensAction_free p q hq)).orientation.opposite =
      (1 + 4 * (DedekindSum.dedekindSumRat q p : ℝ)) / 2 := by
  rw [reducedEtaEvenReal_opposite_eq_cotangentDefect, cotangentDefect_lensAction p q hq,
    lensCotangentSum_eq_dedekindSum q p hq]
  ring

/-- A natural-number coprimality interface for the classical lens-space formula. -/
theorem etaEvenReal_lens_eq_dedekindSum_of_coprime (p q : ℕ) [NeZero p]
    (hq : q.Coprime p) :
    etaEvenReal
        (orientedOrthogonalSphereRoundMetric (lensAction p q)
          (det_lensAction p q) (lensAction_free_of_coprime p q hq))
        (orthogonalSphereQuotientManifold (lensAction p q)
          (det_lensAction p q) (lensAction_free_of_coprime p q hq)).orientation =
      -4 * (DedekindSum.dedekindSumRat (q : ℤ) p : ℝ) := by
  rw [etaEvenReal_eq_cotangentDefect,
    cotangentDefect_lensAction p q ((ZMod.isUnit_iff_coprime q p).2 hq)]
  simpa only [Int.cast_natCast] using
    lensCotangentSum_eq_dedekindSum (q : ℤ) p
      (by simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime q p).2 hq)

end RicciFlow.EtaSignature
