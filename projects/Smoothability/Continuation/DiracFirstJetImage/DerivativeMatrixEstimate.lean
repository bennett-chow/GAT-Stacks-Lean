import Continuation.DiracFirstJetImage.MatrixFirstJetBound

/-! A genuine derivative estimate for the sum of an output coordinate and the
actual smooth compact cutoff-matrix correction. -/
noncomputable section
namespace Smoothability.DiracFirstJetImage
open MeasureTheory
open IndexTheory.Index.Spin4.DiracChartEstimate4
open scoped ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- All L2 inputs are genuine MemLp representatives; the estimate retains both
parts of the derivative of the matrix product. -/
theorem derivative_sum_matrix_eLpNorm_le
    {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B) (v : E)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ x, ‖B x‖ ≤ K ∧ ‖fderiv ℝ B x v‖ ≤ K)
    {u : E → F} (hu : ContDiff ℝ ∞ u) {p : E → G} (hp : ContDiff ℝ ∞ p)
    (huL : MemLp u 2 μ) (hduL : MemLp (fun x => fderiv ℝ u x v) 2 μ)
    (hdpL : MemLp (fun x => fderiv ℝ p x v) 2 μ)
    (hprod : MemLp (fun x => fderiv ℝ (fun y => B y (u y)) x v) 2 μ) :
    (eLpNorm (fun x => fderiv ℝ (fun y => p y + B y (u y)) x v) 2 μ).toReal ≤
      (eLpNorm (fun x => fderiv ℝ p x v) 2 μ).toReal +
        K * ((eLpNorm u 2 μ).toReal + (eLpNorm (fun x => fderiv ℝ u x v) 2 μ).toReal) := by
  have hi : (fun x => fderiv ℝ (fun y => p y + B y (u y)) x v) =
      (fun x => fderiv ℝ p x v) + (fun x => fderiv ℝ (fun y => B y (u y)) x v) := by
    funext x
    exact congrArg (fun L : E →L[ℝ] G => L v)
      (fderiv_add (hp.differentiable (by simp) x)
        ((hB.clm_apply hu).differentiable (by simp) x))
  have hsum : MemLp (fun x => fderiv ℝ (fun y => p y + B y (u y)) x v) 2 μ := by
    rw [hi]
    exact hdpL.add hprod
  have htriangle :=
    toReal_eLpNorm_le_of_norm_le_add_sum (B := 1) (by norm_num)
      hsum.aestronglyMeasurable hdpL (fun _ : Unit => hprod) (fun x => by
        rw [congrFun hi x]
        simpa only [Pi.add_apply, Fintype.sum_unique, one_mul] using
          norm_add_le (fderiv ℝ p x v) (fderiv ℝ (fun y => B y (u y)) x v))
  have hmatrix := IndexTheory.Index.ZeroOrderH1.derivative_matrix_product_toLp_le
    hB v hK hbound hu huL hduL hprod
  simp only [Lp.norm_toLp] at hmatrix
  calc
    _ ≤ (eLpNorm (fun x => fderiv ℝ p x v) 2 μ).toReal +
        (eLpNorm (fun x => fderiv ℝ (fun y => B y (u y)) x v) 2 μ).toReal := by
      simpa only [Fintype.sum_unique, one_mul] using htriangle
    _ ≤ _ := add_le_add le_rfl hmatrix
end Smoothability.DiracFirstJetImage
