/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.LensAction
import RicciFlow.NumberTheory.DedekindSum.Fourier

/-!
# Rational evaluation of the lens cotangent expression

This finite calculation joins the oriented matrix action to the rational
Dedekind sum. It is independent of the spectral eta definition and theorem.
-/

noncomputable section

namespace RicciFlow.EtaSignature

/-- The finite lens cotangent expression evaluates to the rational Dedekind sum. -/
theorem lensCotangentSum_eq_dedekindSum (q : ℤ) (p : ℕ) [NeZero p]
    (hq : IsUnit (q : ZMod p)) :
    lensCotangentSum p (q : ZMod p) = -4 * (DedekindSum.dedekindSumRat q p : ℝ) := by
  have hzero :
      Real.cot (Real.pi * ((0 : ZMod p).val : ℝ) / (p : ℝ)) *
        Real.cot (Real.pi * (((q : ZMod p) * 0).val : ℝ) / (p : ℝ)) = 0 := by
    simp [Real.cot_eq_cos_div_sin]
  have hsum :
      (∑ k ∈ Finset.univ.erase (0 : ZMod p),
        Real.cot (Real.pi * k.val / p) * Real.cot (Real.pi * ((q : ZMod p) * k).val / p)) =
      ∑ k : ZMod p,
        Real.cot (Real.pi * k.val / p) * Real.cot (Real.pi * ((q : ZMod p) * k).val / p) := by
    simpa only [hzero, add_zero] using
      Finset.sum_erase_add Finset.univ
        (fun k : ZMod p => Real.cot (Real.pi * k.val / p) *
          Real.cot (Real.pi * ((q : ZMod p) * k).val / p)) (Finset.mem_univ 0)
  rw [lensCotangentSum, hsum, DedekindSum.cotangent_sum q p hq]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

end RicciFlow.EtaSignature
