import IndexTheory.SpinCIndex.BilinearSecondJet
import IndexTheory.Analysis.RadialIntegralSecondDerivative

/-!
# Weighted radial integration of a source with vanishing first jet

This is a local calculus ingredient for the graded transport coefficient.
The source is an actual function; no heat coefficient formula is assumed.
The unchanged generic radial integration theorem is due to the existing Ayush
layer. Original spinor chart and transport identities remain separate inputs.
-/

noncomputable section
open Set Filter DifferentialGeometry.Integral
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth outer weight contributes only its value at the center when the
radial source has zero value and first jet. The radial factor is exactly 1/(k+3). -/
theorem fderiv_fderiv_weighted_radial_of_zero_first_jet
    (k : ℕ) {j f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ 2 f U)
    (h0 : (0 : E) ∈ U) (hj : ContDiffAt ℝ 2 j 0)
    (hf0 : f 0 = 0) (hDf0 : fderiv ℝ f 0 = 0) (X Y : E) :
    fderiv ℝ (fderiv ℝ (fun y => j y * radialIntegral k f y)) 0 X Y =
      j 0 * (((k + 3 : ℕ) : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) 0 X Y) := by
  have hr : ContDiffAt ℝ 2 (radialIntegral k f) 0 :=
    (contDiffOn_radialIntegral 2 k hU hstar hf).contDiffAt (hU.mem_nhds h0)
  have hr0 : radialIntegral k f 0 = 0 := by
    rw [radialIntegral_zero, hf0, smul_zero]
  have hDr0 : fderiv ℝ (radialIntegral k f) 0 = 0 := by
    rw [fderiv_radialIntegral k hU hstar (hf.of_le (by norm_num)) h0,
      radialIntegral_zero, hDf0, smul_zero]
  rw [fderiv_fderiv_mul_of_zero_first_jet hj hr hr0 hDr0,
    fderiv_fderiv_radialIntegral_zero k hU hstar hf h0]
  rfl

end IndexTheory.SpinCIndex
