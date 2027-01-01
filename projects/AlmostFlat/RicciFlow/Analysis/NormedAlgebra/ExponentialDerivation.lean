/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! # Exponentials of continuous derivations preserve bilinear products

For a continuous bilinear product on a real Banach space, the exponential of a
bounded derivation preserves that product. Neither associativity nor nilpotence
is assumed. The proof differentiates the conjugated product along the scalar
exponential curve, using the existing one-parameter exponential derivative.
-/

noncomputable section
namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _

/-- The convergent operator exponential of a continuous derivation preserves
its continuous bilinear product. -/
theorem exp_map_bilinear (D : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (hD : ∀ x y, D (B x y) = B (D x) y + B x (D y)) (x y : E) :
    NormedSpace.exp D (B x y) = B (NormedSpace.exp D x) (NormedSpace.exp D y) := by
  let f (t : ℝ) := NormedSpace.exp (t • -D)
    (B (NormedSpace.exp (t • D) x) (NormedSpace.exp (t • D) y))
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have hu (z : E) : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • D) z)
        (D (NormedSpace.exp (t • D) z)) t := by
      simpa only [mul_apply_eq_comp, map_zero, add_zero] using
        (hasDerivAt_exp_smul_const' D t).clm_apply (hasDerivAt_const t z)
    have hB := B.hasDerivAt_of_bilinear (fun _ => hu x) (fun _ => hu y)
    have hm := (hasDerivAt_exp_smul_const (-D) t).clm_apply hB
    convert hm using 1
    simp only [mul_apply_eq_comp, _root_.neg_apply, map_neg]
    rw [add_comm (B _ (D _)), ← hD, neg_add_cancel]
  have hc := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) (1 : ℝ) 0
  have hinv : NormedSpace.exp D * NormedSpace.exp (-D) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl D).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have heq := congrArg (fun z => NormedSpace.exp D z) hc
  calc
    NormedSpace.exp D (B x y) = NormedSpace.exp D (NormedSpace.exp (-D)
        (B (NormedSpace.exp D x) (NormedSpace.exp D y))) := by
      simpa only [f, one_smul, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
        using heq.symm
    _ = (NormedSpace.exp D * NormedSpace.exp (-D))
        (B (NormedSpace.exp D x) (NormedSpace.exp D y)) := rfl
    _ = B (NormedSpace.exp D x) (NormedSpace.exp D y) := by
      rw [hinv, one_apply_eq_self]
end ContinuousLinearMap
