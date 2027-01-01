import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness

/-! # The radial transport equation for vector-valued integrals -/
noncomputable section
open Set

namespace DifferentialGeometry.Integral
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The Euler transport equation for a radial integral, including zero time.
The weight is the actual integration exponent plus one. -/
theorem smul_deriv_radialIntegral_smul_add
    (k : ℕ) {f : E → F} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ 1 f U)
    (x : E) (t : ℝ) (ht : t • x ∈ U) :
    t • deriv (fun s : ℝ => radialIntegral k f (s • x)) t +
      (k + 1 : ℝ) • radialIntegral k f (t • x) = f (t • x) := by
  have hA := contDiffOn_radialIntegral 1 k hU hstar hf
  have hAd : DifferentiableAt ℝ (radialIntegral k f) (t • x) :=
    (hA.contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero
  have hB : DifferentiableAt ℝ (fun s : ℝ => radialIntegral k f (s • x)) t := by
    simpa only [Function.comp_def] using
      hAd.comp t (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s • x) t)
  have h₁ := hasDerivAt_radialIntegral_smul k hU hstar hf.continuousOn ht
  have h₂ := hB.hasDerivAt.scomp_of_eq 1 (hasDerivAt_mul_const t) (by simp)
  have heq : t • deriv (fun s : ℝ => radialIntegral k f (s • x)) t =
      f (t • x) - (k + 1 : ℝ) • radialIntegral k f (t • x) := by
    apply HasDerivAt.unique _ h₁
    simpa only [Function.comp_def, mul_smul] using h₂
  rw [heq, sub_add_cancel]

end DifferentialGeometry.Integral
