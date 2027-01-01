import Continuation.DiracRadialIntegral.RadialIntegral

/-! The Euler equation for weighted radial integrals, including the center. -/

noncomputable section

open Set

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A continuous source suffices for the radial Euler identity at every admissible time.
At zero the identity follows from the integral's center value; no derivative there is asserted. -/
theorem smul_deriv_radialIntegral_smul_add
    (k : ℕ) {f : E → F} {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hf : ContinuousOn f U) (x : E) (t : ℝ) (ht : t • x ∈ U) :
    t • deriv (fun s : ℝ => radialIntegral k f (s • x)) t +
      (k + 1 : ℝ) • radialIntegral k f (t • x) = f (t • x) := by
  by_cases ht0 : t = 0
  · subst t
    simp only [zero_smul, zero_add, radialIntegral_zero]
    simpa only [Nat.cast_add, Nat.cast_one] using
      smul_inv_smul₀ (by positivity : (k + 1 : ℝ) ≠ 0) (f 0)
  · have hunit := hasDerivAt_radialIntegral_smul k hU hstar hf ht
    have hdiv := (hasDerivAt_id t).div_const t
    have hd := hunit.scomp_of_eq t hdiv (div_self ht0).symm
    have heq : (fun s : ℝ => radialIntegral k f ((s / t) • (t • x))) =
        fun s : ℝ => radialIntegral k f (s • x) := by
      funext s
      rw [smul_smul, div_mul_cancel₀ _ ht0]
    change HasDerivAt (fun s : ℝ => radialIntegral k f ((s / t) • (t • x)))
      ((1 / t) • (f (t • x) - (k + 1 : ℝ) • radialIntegral k f (t • x))) t at hd
    rw [heq] at hd
    rw [hd.deriv, one_div, smul_inv_smul₀ ht0, sub_add_cancel]

end MeasureTheory
