import Continuation.SpinCCompatibility.Donor.DiracFiniteEstimates
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Exact fixed-donor two-lemma matrix derivative slice. Selected narrow slice;
no H1 map, variation, completed multiplier or higher Sobolev carrier is imported. -/
noncomputable section
namespace IndexTheory.Index.ZeroOrderH1
open MeasureTheory Filter Set
open scoped Topology ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [MeasurableSpace E] in
/-- A fixed smooth compact matrix field has one bound for its value and a
fixed directional derivative, chosen before all input functions. -/
theorem exists_matrix_firstJet_bound (B : E → F →L[ℝ] G)
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (v : E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖B x‖ ≤ K ∧ ‖fderiv ℝ B x v‖ ≤ K := by
  obtain ⟨K₀,hK₀⟩ := hBc.exists_bound_of_continuous hB.continuous
  obtain ⟨K₁,hK₁⟩ := (hBc.fderiv_apply ℝ v).exists_bound_of_continuous
    ((hB.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact ⟨max (max K₀ K₁) 0,le_max_right _ _, fun x =>
    ⟨(hK₀ x).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hK₁ x).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩

/-- The actual product derivative has an L2 bound. No derivative of the input
is assumed to vanish and the two lower-order terms are separately controlled. -/
theorem derivative_matrix_product_toLp_le
    {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B) (v : E)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ x, ‖B x‖ ≤ K ∧ ‖fderiv ℝ B x v‖ ≤ K)
    {u : E → F} (hu : ContDiff ℝ ∞ u)
    (huL : MemLp u 2 μ) (hduL : MemLp (fun x => fderiv ℝ u x v) 2 μ)
    (hprod : MemLp (fun x => fderiv ℝ (fun y => B y (u y)) x v) 2 μ) :
    ‖hprod.toLp _‖ ≤ K * (‖huL.toLp u‖ + ‖hduL.toLp _‖) := by
  have hbnd (x : E) : ‖fderiv ℝ (fun y => B y (u y)) x v‖ ≤
      K * (‖u x‖ + ∑ _ : Unit, ‖fderiv ℝ u x v‖) := by
    rw [fderiv_clm_apply (hB.differentiable (by simp) x) (hu.differentiable (by simp) x)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      Fintype.sum_unique]
    calc
      _ ≤ ‖B x (fderiv ℝ u x v)‖ + ‖(fderiv ℝ B x v) (u x)‖ := norm_add_le _ _
      _ ≤ K * ‖fderiv ℝ u x v‖ + K * ‖u x‖ :=
        add_le_add (((B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound x).1
          (norm_nonneg _)))
          (((fderiv ℝ B x v).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound x).2
            (norm_nonneg _)))
      _ = _ := by ring
  simpa only [Fintype.sum_unique] using
    Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum hK hprod huL
      (fun _ : Unit => hduL) hbnd

end IndexTheory.Index.ZeroOrderH1
