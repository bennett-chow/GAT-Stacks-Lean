import IndexTheory.Analysis.RadialIntegralSecondDerivative
import DifferentialGeometry.Geometry.Comparison.Volume.NormalJacobian

/-! # The second jet of a Jacobian-weighted radial integral -/
noncomputable section
open Set Filter
open scoped Topology
namespace DifferentialGeometry.Integral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fderiv_fderiv_mul_of_first_jet
    {j f : E → ℝ} {x : E} (hj : ContDiffAt ℝ 2 j x) (hf : ContDiffAt ℝ 2 f x)
    (hj0 : j x = 1) (hdj : fderiv ℝ j x = 0) (hf0 : f x = 0) :
    fderiv ℝ (fderiv ℝ (fun y => j y * f y)) x = fderiv ℝ (fderiv ℝ f) x := by
  have heq : fderiv ℝ (fun y => j y * f y) =ᶠ[𝓝 x]
      fun y => j y • fderiv ℝ f y + f y • fderiv ℝ j y := by
    filter_upwards [hj.eventually (by norm_num), hf.eventually (by norm_num)] with y hyj hyf
    exact fderiv_fun_mul (hyj.differentiableAt (by norm_num)) (hyf.differentiableAt (by norm_num))
  have hjd := hj.differentiableAt (by norm_num)
  have hfd := hf.differentiableAt (by norm_num)
  have hDj := (hj.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hDf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [heq.fderiv_eq]
  have h := (hjd.hasFDerivAt.smul hDf.hasFDerivAt).add (hfd.hasFDerivAt.smul hDj.hasFDerivAt)
  have h' := h.fderiv
  simp only [hj0, hdj, hf0, one_smul, zero_smul, ContinuousLinearMap.zero_smulRight,
    ContinuousLinearMap.smulRight_zero, add_zero] at h'
  convert h' using 1

/-- A unit scalar weight with zero first jet leaves the second center jet of a
radial integral unchanged when the source vanishes at the center. -/
theorem fderiv_fderiv_mul_radialIntegral_zero
    (k : ℕ) {j f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ 2 f U)
    (h0 : (0 : E) ∈ U) (hj : ContDiffAt ℝ 2 j 0)
    (hj0 : j 0 = 1) (hdj : fderiv ℝ j 0 = 0) (hf0 : f 0 = 0) :
    fderiv ℝ (fderiv ℝ (fun y => j y * radialIntegral k f y)) 0 =
      ((k + 3 : ℕ) : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) 0 := by
  rw [fderiv_fderiv_mul_of_first_jet hj
    ((contDiffOn_radialIntegral 2 k hU hstar hf).contDiffAt (hU.mem_nhds h0))
    hj0 hdj (by rw [radialIntegral_zero, hf0, smul_zero])]
  exact fderiv_fderiv_radialIntegral_zero k hU hstar hf h0

end DifferentialGeometry.Integral
