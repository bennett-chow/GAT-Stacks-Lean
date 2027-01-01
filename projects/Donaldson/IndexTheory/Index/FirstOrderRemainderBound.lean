import IndexTheory.Index.CliffordSecondOrderReduction4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.FirstOrderRemainderBound
open Spin4.CliffordSecondOrderReduction4
open scoped BigOperators ContDiff Topology
variable {E F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]

/-- Explicit coefficient weight for all five lower groups, using only first coefficient derivatives. -/
def coefficientWeight (A : ι → E → G →L[ℝ] F) (B : E → G →L[ℝ] F)
    (a : ι → E → F →L[ℝ] G) (b : E → F →L[ℝ] G) (v : ι → E) (x : E) : ℝ :=
  (∑ i, ∑ j, ‖A i x‖ * ‖fderiv ℝ (a j) x (v i)‖ * ‖v j‖) +
  (∑ i, ‖A i x‖ * ‖fderiv ℝ b x (v i)‖) +
  (∑ i, ‖A i x‖ * ‖b x‖ * ‖v i‖) +
  (∑ j, ‖B x‖ * ‖a j x‖ * ‖v j‖) + ‖B x‖ * ‖b x‖

theorem coefficientWeight_nonneg (A : ι → E → G →L[ℝ] F) (B : E → G →L[ℝ] F)
    (a : ι → E → F →L[ℝ] G) (b : E → F →L[ℝ] G) (v : ι → E) (x : E) :
    0 ≤ coefficientWeight A B a b v x := by
  unfold coefficientWeight
  positivity

private theorem nested_norm_le (A : G →L[ℝ] F) (a : F →L[ℝ] G)
    (z : F) (t : ℝ) (hz : ‖z‖ ≤ t) : ‖A (a z)‖ ≤ (‖A‖ * ‖a‖) * t := by
  calc
    ‖A (a z)‖ ≤ ‖A‖ * ‖a z‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (‖a‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (a.le_opNorm z) (norm_nonneg A)
    _ = (‖A‖ * ‖a‖) * ‖z‖ := (mul_assoc _ _ _).symm
    _ ≤ (‖A‖ * ‖a‖) * t :=
      mul_le_mul_of_nonneg_left hz (mul_nonneg (norm_nonneg A) (norm_nonneg a))

/-- Pointwise norm estimate derived directly from the five literal groups.
No differentiability or desired operator estimate is an input. -/
theorem norm_lowerRemainder_le (A : ι → E → G →L[ℝ] F) (B : E → G →L[ℝ] F)
    (a : ι → E → F →L[ℝ] G) (b : E → F →L[ℝ] G) (v : ι → E)
    (u : E → F) (x : E) :
    ‖lowerRemainder A B a b v u x‖ ≤
      coefficientWeight A B a b v x * (‖fderiv ℝ u x‖ + ‖u x‖) := by
  let S := ‖fderiv ℝ u x‖ + ‖u x‖
  have hval : ‖u x‖ ≤ S := le_add_of_nonneg_left (norm_nonneg _)
  have hder (j : ι) : ‖fderiv ℝ u x (v j)‖ ≤ ‖v j‖ * S := by
    calc
      _ ≤ ‖fderiv ℝ u x‖ * ‖v j‖ := (fderiv ℝ u x).le_opNorm _
      _ ≤ S * ‖v j‖ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
      _ = ‖v j‖ * S := mul_comm _ _
  have h1 : ‖∑ i, ∑ j, A i x ((fderiv ℝ (a j) x (v i)) (fderiv ℝ u x (v j)))‖ ≤
      (∑ i, ∑ j, ‖A i x‖ * ‖fderiv ℝ (a j) x (v i)‖ * ‖v j‖) * S := by
    calc
      _ ≤ ∑ i, ‖∑ j, A i x ((fderiv ℝ (a j) x (v i)) (fderiv ℝ u x (v j)))‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, (‖A i x‖ * ‖fderiv ℝ (a j) x (v i)‖ * ‖v j‖) * S := by
        apply Finset.sum_le_sum
        intro i _
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j _
        simpa only [mul_assoc] using nested_norm_le (A i x) (fderiv ℝ (a j) x (v i))
          (fderiv ℝ u x (v j)) _ (hder j)
      _ = _ := by simp only [Finset.sum_mul]
  have h2 : ‖∑ i, A i x ((fderiv ℝ b x (v i)) (u x))‖ ≤
      (∑ i, ‖A i x‖ * ‖fderiv ℝ b x (v i)‖) * S := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => nested_norm_le _ _ _ _ hval)
  have h3 : ‖∑ i, A i x (b x (fderiv ℝ u x (v i)))‖ ≤
      (∑ i, ‖A i x‖ * ‖b x‖ * ‖v i‖) * S := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_assoc] using nested_norm_le (A i x) (b x) _ _ (hder i)
  have h4 : ‖∑ j, B x (a j x (fderiv ℝ u x (v j)))‖ ≤
      (∑ j, ‖B x‖ * ‖a j x‖ * ‖v j‖) * S := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    simpa only [mul_assoc] using nested_norm_le (B x) (a j x) _ _ (hder j)
  have h5 := nested_norm_le (B x) (b x) (u x) S hval
  exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le h1 h2) h3) h4) h5).trans_eq (by
      simp only [coefficientWeight, add_mul, S])

/-- Finite C1 coefficients produce one compact local ball and constant before
all spinor functions. The ball may be constrained to any prescribed open neighborhood. -/
theorem exists_closedBall_bound [ProperSpace E]
    (A : ι → E → G →L[ℝ] F) (B : E → G →L[ℝ] F)
    (a : ι → E → F →L[ℝ] G) (b : E → F →L[ℝ] G) (v : ι → E)
    {x : E} (hA : ∀ i, ContinuousAt (A i) x) (hB : ContinuousAt B x)
    (ha : ∀ j, ContDiffAt ℝ 1 (a j) x) (hb : ContDiffAt ℝ 1 b x)
    {Ω : Set E} (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    ∃ C ≥ 0, ∃ r > 0, IsCompact (Metric.closedBall x r) ∧
      Metric.closedBall x r ⊆ Ω ∧
      ∀ y ∈ Metric.closedBall x r, ∀ u : E → F,
        ‖lowerRemainder A B a b v u y‖ ≤ C * (‖fderiv ℝ u y‖ + ‖u y‖) := by
  have ha' (j : ι) : ContinuousAt (a j) x := (ha j).continuousAt
  have hda (j : ι) : ContinuousAt (fderiv ℝ (a j)) x :=
    ((ha j).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hb' : ContinuousAt b x := hb.continuousAt
  have hdb : ContinuousAt (fderiv ℝ b) x :=
    (hb.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hw : ContinuousAt (coefficientWeight A B a b v) x := by
    unfold coefficientWeight
    fun_prop
  have hev : ∀ᶠ y in 𝓝 x, coefficientWeight A B a b v y < coefficientWeight A B a b v x + 1 :=
    hw.eventually_lt continuousAt_const (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and (hΩ.mem_nhds hx))
  refine ⟨coefficientWeight A B a b v x + 1,
    add_nonneg (coefficientWeight_nonneg A B a b v x) zero_le_one, r / 2, by positivity,
    isCompact_closedBall x (r / 2), ?_, ?_⟩
  · intro y hy
    exact (hball (lt_of_le_of_lt hy (by linarith))).2
  · intro y hy u
    exact (norm_lowerRemainder_le A B a b v u y).trans
      (mul_le_mul_of_nonneg_right (hball (lt_of_le_of_lt hy (by linarith))).1.le
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))
end IndexTheory.Index.FirstOrderRemainderBound
