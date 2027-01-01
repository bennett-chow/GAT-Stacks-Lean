import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness

/-! # The second derivative of a radial integral -/
noncomputable section
open Set Filter
open scoped Topology

namespace DifferentialGeometry.Integral
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Each spatial derivative contributes another radial weight. -/
theorem fderiv_fderiv_radialIntegral (k : ℕ) {f : E → F} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ 2 f U)
    {x : E} (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ (radialIntegral k f)) x =
      radialIntegral (k + 2) (fderiv ℝ (fderiv ℝ f)) x := by
  have heq : fderiv ℝ (radialIntegral k f) =ᶠ[𝓝 x]
      radialIntegral (k + 1) (fderiv ℝ f) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fderiv_radialIntegral k hU hstar (hf.of_le (by norm_num)) hy
  rw [heq.fderiv_eq]
  exact fderiv_radialIntegral (k + 1) hU hstar
    (hf.fderiv_of_isOpen hU (by norm_num)) hx

/-- At the center, the second derivative of the radial integral has the exact
weight `1 / (k + 3)`, including the unweighted first transport integral. -/
theorem fderiv_fderiv_radialIntegral_zero [CompleteSpace F] (k : ℕ) {f : E → F} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ 2 f U)
    (h0 : (0 : E) ∈ U) :
    fderiv ℝ (fderiv ℝ (radialIntegral k f)) 0 =
      ((k + 3 : ℕ) : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) 0 := by
  rw [fderiv_fderiv_radialIntegral k hU hstar hf h0, radialIntegral_zero]

end DifferentialGeometry.Integral
