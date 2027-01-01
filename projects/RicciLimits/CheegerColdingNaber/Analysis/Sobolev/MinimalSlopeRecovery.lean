/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedEnergy
import CheegerColdingNaber.Analysis.Sobolev.BoundedRelaxedRecovery
import CheegerColdingNaber.MeasureTheory.L2MajorantConvergence

/-! Actual upper slopes converge strongly along recovery of a minimal slope. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- If majorants recover a minimal relaxed slope strongly, the actual slopes
of the same recovery functions converge strongly to that minimum as well.
The statement is about the original recovery, not a replacement subsequence. -/
theorem IsMinimalRelaxedSlope.tendsto_actual_slopes {μ : Measure X} {f g : Lp ℝ 2 μ}
    (hmin : IsMinimalRelaxedSlope μ f g)
    {a b c : ℕ → Lp ℝ 2 μ} {F : ℕ → X → ℝ} {K : ℕ → ℝ≥0}
    (hF : ∀ n, LipschitzWith (K n) (F n)) (hFa : ∀ n, F n =ᵐ[μ] a n)
    (hcRep : ∀ n, c n =ᵐ[μ] fun x => (pointwiseLipschitz (F n) x).toReal)
    (hFb : ∀ n, ∀ᵐ x ∂μ, (pointwiseLipschitz (F n) x).toReal ≤ b n x)
    (ha : Tendsto a atTop (𝓝 f)) (hb : Tendsto b atTop (𝓝 g)) :
    Tendsto c atTop (𝓝 g) := by
  have hrel (n : ℕ) : IsRelaxedSlope μ (a n) (c n) := by
    apply subset_closure
    exact ⟨F n, K n, hF n, hFa n, (hcRep n).mono fun x hx => hx.symm.le⟩
  have hc0 (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ c n x :=
    (hcRep n).mono fun x hx => hx ▸ ENNReal.toReal_nonneg
  have hcb (n : ℕ) : ∀ᵐ x ∂μ, c n x ≤ b n x := by
    filter_upwards [hcRep n, hFb n] with x hx hy
    exact hx.trans_le hy
  have hnormle (n : ℕ) : ‖c n‖ ≤ ‖b n‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hc0 n, hcb n] with x hx hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg (hx.trans hy)] using hy
  have hnorm : Tendsto (fun n => ‖c n‖) atTop (𝓝 ‖g‖) := by
    apply tendsto_order.mpr
    constructor
    · intro r hr
      let S : Set (Lp ℝ 2 μ) := {u | ∃ v, IsRelaxedSlope μ u v ∧ ‖v‖ ≤ r}
      have hS : IsClosed S := isClosed_exists_relaxedSlope_norm_le μ r
      have hfS : f ∈ Sᶜ := by
        rintro ⟨v, hv, hvr⟩
        exact (hr.trans_le (hmin.2 v hv)).not_ge hvr
      filter_upwards [ha.eventually (hS.isOpen_compl.mem_nhds hfS)] with n hn
      by_contra hnr
      exact hn ⟨c n, hrel n, le_of_not_gt hnr⟩
    · intro r hr
      exact (((continuous_norm.tendsto g).comp hb).eventually (gt_mem_nhds hr)).mono
        fun n hn => (hnormle n).trans_lt hn
  exact Lp.tendsto_of_nonneg_majorants hc0 hcb hb hnorm

/-- Every minimal relaxed slope for a finite Borel measure is recovered by
actual Lipschitz functions and their actual upper slopes, both strongly in L2.
The squared actual-slope integrals converge to the minimum's squared norm. -/
theorem IsMinimalRelaxedSlope.exists_lipschitz_recovery
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f g : Lp ℝ 2 μ}
    (hmin : IsMinimalRelaxedSlope μ f g) :
    ∃ a c : ℕ → Lp ℝ 2 μ, ∃ F : ℕ → X → ℝ, ∃ K : ℕ → ℝ≥0,
      (∀ n, LipschitzWith (K n) (F n)) ∧ (∀ n, F n =ᵐ[μ] a n) ∧
      (∀ n, c n =ᵐ[μ] fun x => (pointwiseLipschitz (F n) x).toReal) ∧
      Tendsto a atTop (𝓝 f) ∧ Tendsto c atTop (𝓝 g) ∧
      Tendsto (fun n => ∫ x, (pointwiseLipschitz (F n) x).toReal ^ 2 ∂μ)
        atTop (𝓝 (‖g‖ ^ 2)) := by
  obtain ⟨a, b, F, K, hF, hFa, hFb, ha, hb⟩ :=
    (isRelaxedSlope_iff_exists_sequence μ f g).mp hmin.1
  have hmem (n : ℕ) := (hF n).memLp_pointwiseLipschitz_toReal (μ := μ)
  let c (n : ℕ) : Lp ℝ 2 μ := (hmem n).toLp _
  have hcRep (n : ℕ) : c n =ᵐ[μ] fun x => (pointwiseLipschitz (F n) x).toReal :=
    (hmem n).coeFn_toLp
  have hc := hmin.tendsto_actual_slopes hF hFa hcRep hFb ha hb
  have heq (n : ℕ) : (∫ x, (pointwiseLipschitz (F n) x).toReal ^ 2 ∂μ) = ‖c n‖ ^ 2 := by
    rw [Lp.norm_sq_eq_integral_sq]
    exact integral_congr_ae ((hcRep n).symm.fun_comp fun t => t ^ 2)
  refine ⟨a, c, F, K, hF, hFa, hcRep, ha, hc, ?_⟩
  simpa only [heq, Function.comp_def] using ((continuous_norm.tendsto g).comp hc).pow 2

/-- For finite Borel measures, a bounded relaxed function has uniformly bounded
actual Lipschitz recovery whose actual upper slopes converge to its minimum. -/
theorem IsMinimalRelaxedSlope.exists_bounded_lipschitz_recovery
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f g : Lp ℝ 2 μ}
    (hmin : IsMinimalRelaxedSlope μ f g) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ᵐ x ∂μ, |f x| ≤ M) :
    ∃ a c : ℕ → Lp ℝ 2 μ, ∃ F : ℕ → X → ℝ, ∃ K : ℕ → ℝ≥0,
      (∀ n, LipschitzWith (K n) (F n)) ∧ (∀ n x, |F n x| ≤ M) ∧
      (∀ n, F n =ᵐ[μ] a n) ∧
      (∀ n, c n =ᵐ[μ] fun x => (pointwiseLipschitz (F n) x).toReal) ∧
      Tendsto a atTop (𝓝 f) ∧ Tendsto c atTop (𝓝 g) := by
  obtain ⟨a, b, F, K, hF, hFM, hFa, hFb, ha, hb⟩ :=
    hmin.1.exists_bounded_recovery hM hfM
  have hmem (n : ℕ) := (hF n).memLp_pointwiseLipschitz_toReal (μ := μ)
  let c (n : ℕ) : Lp ℝ 2 μ := (hmem n).toLp _
  have hcRep (n : ℕ) : c n =ᵐ[μ] fun x => (pointwiseLipschitz (F n) x).toReal :=
    (hmem n).coeFn_toLp
  exact ⟨a, c, F, K, hF, hFM, hFa, hcRep, ha,
    hmin.tendsto_actual_slopes hF hFa hcRep hFb ha hb⟩
end MeasureTheory
