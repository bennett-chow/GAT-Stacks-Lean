import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Sequences

/-! Transfer the original integral norm identity from a dense smooth image
to a regularity completion with uniformly bounded point evaluations. This
does not assert smoothness of the resulting representatives. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace IndexTheory.SpinCIndex.ProDenseEvaluationNormConsumer

variable {X S G H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {B : X → Type*} [∀ x, NormedAddCommGroup (B x)]
  [∀ x, NormedSpace ℂ (B x)]

/-- A uniform evaluation bound and the original integral norm law on a
dense image give that law on the entire completion. -/
theorem integral_norm_sq_of_dense_evaluation
    (μ : Measure X) [IsFiniteMeasure μ]
    (J : G →L[ℂ] H) (lift : S → G) (hd : DenseRange lift)
    (ev : ∀ x, G →L[ℂ] B x)
    (A : ℝ) (hA : 0 ≤ A) (hev : ∀ x, ‖ev x‖ ≤ A)
    (hi : ∀ s, Integrable (fun x => ‖ev x (lift s)‖ ^ 2) μ)
    (hn : ∀ s, (∫ x, ‖ev x (lift s)‖ ^ 2 ∂μ) = ‖J (lift s)‖ ^ 2)
    (w : G) :
    Integrable (fun x => ‖ev x w‖ ^ 2) μ ∧
      (∫ x, ‖ev x w‖ ^ 2 ∂μ) = ‖J w‖ ^ 2 := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hd w)
  choose s hs using hu
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => ‖ev x (u n)‖ ^ 2) μ := by
    rw [← hs n]
    exact (hi (s n)).aestronglyMeasurable
  have hlimit : ∀ᵐ x ∂μ, Tendsto (fun n => ‖ev x (u n)‖ ^ 2) atTop
      (𝓝 (‖ev x w‖ ^ 2)) :=
    Eventually.of_forall fun x => (((ev x).continuous.tendsto w).comp ht).norm.pow 2
  have hwmeas := aestronglyMeasurable_of_tendsto_ae atTop hm hlimit
  have hwint : Integrable (fun x => ‖ev x w‖ ^ 2) μ := by
    apply (integrable_const ((A * ‖w‖) ^ 2)).mono' hwmeas
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((ev x).le_of_opNorm_le (hev x) w) 2
  obtain ⟨C, hC, hCu⟩ := ht.cauchySeq.isBounded_range.exists_pos_norm_le
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖‖ev x (u n)‖ ^ 2‖ ≤ (A * C) ^ 2 := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact ((ev x).le_of_opNorm_le (hev x) (u n)).trans
      (mul_le_mul_of_nonneg_left (hCu (u n) (mem_range_self n)) hA)
  have htint := tendsto_integral_of_dominated_convergence
    (fun _ : X => (A * C) ^ 2) hm (integrable_const _) hb hlimit
  have htnorm : Tendsto (fun n => ∫ x, ‖ev x (u n)‖ ^ 2 ∂μ) atTop
      (𝓝 (‖J w‖ ^ 2)) := by
    have heq (n : ℕ) : (∫ x, ‖ev x (u n)‖ ^ 2 ∂μ) = ‖J (u n)‖ ^ 2 := by
      rw [← hs n]
      exact hn (s n)
    simp_rw [heq]
    exact ((J.continuous.tendsto w).comp ht).norm.pow 2
  exact ⟨hwint, tendsto_nhds_unique htint htnorm⟩

#check @integral_norm_sq_of_dense_evaluation
#print axioms integral_norm_sq_of_dense_evaluation

end IndexTheory.SpinCIndex.ProDenseEvaluationNormConsumer
