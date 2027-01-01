/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.MinimalRelaxedSlopeChainRule
import CheegerColdingNaber.Analysis.Sobolev.RelaxedEnergy
import CheegerColdingNaber.Analysis.Calculus.BoundedSmoothApproximation

/-! Bounded functions are dense with their exact minimal relaxed slopes. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology ContDiff
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Every relaxed-domain function is a strong L2 limit of bounded functions
whose exact minimal slopes also converge strongly. Their unhalved energies
converge to the original energy. The measure and the function domain stay fixed. -/
theorem IsMinimalRelaxedSlope.exists_bounded_approximation {f g : Lp ℝ 2 μ}
    (hmin : IsMinimalRelaxedSlope μ f g) :
    ∃ a b : ℕ → Lp ℝ 2 μ, ∃ C : ℕ → ℝ≥0,
      (∀ n, ∀ᵐ x ∂μ, |a n x| ≤ C n) ∧
      (∀ n, IsMinimalRelaxedSlope μ (a n) (b n)) ∧
      Tendsto a atTop (𝓝 f) ∧ Tendsto b atTop (𝓝 g) ∧
      Tendsto (fun n => relaxedSlopeEnergy μ (a n)) atTop (𝓝 (relaxedSlopeEnergy μ f)) := by
  obtain ⟨ψ, hLip, hzero, hsmooth, hmono, hbounded, hψlim, hderivlim⟩ :=
    Real.exists_bounded_smooth_contractions
  choose C hC using hbounded
  have hC1 (n : ℕ) : ContDiff ℝ 1 (ψ n) := (hsmooth n).of_le (by simp)
  have hdcont (n : ℕ) : Continuous (deriv (ψ n)) := (contDiff_one_iff_deriv.mp (hC1 n)).2
  have hdbound (n : ℕ) (t : ℝ) : |deriv (ψ n) t| ≤ 1 := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using
      (norm_deriv_le_of_lipschitz (x₀ := t) (hLip n))
  let α (n : ℕ) (x : X) := deriv (ψ n) (f x)
  have hα (n : ℕ) : AEStronglyMeasurable (α n) μ :=
    (hdcont n).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  have hαbound (n : ℕ) : ∀ᵐ x ∂μ, |α n x| ≤ 1 :=
    Eventually.of_forall fun x => hdbound n (f x)
  have hαTop (n : ℕ) : MemLp (α n) ⊤ μ := memLp_top_of_bound (hα n) 1
    (by simpa only [Real.norm_eq_abs] using hαbound n)
  have hbMem (n : ℕ) : MemLp (fun x => α n x * g x) 2 μ :=
    (hαTop n).fun_mul (Lp.memLp g)
  let a (n : ℕ) : Lp ℝ 2 μ := (hLip n).compLp (hzero n) f
  let b (n : ℕ) : Lp ℝ 2 μ := (hbMem n).toLp _
  have haRep (n : ℕ) : a n =ᵐ[μ] fun x => ψ n (f x) := (hLip n).coeFn_compLp (hzero n) f
  have hbRep (n : ℕ) : b n =ᵐ[μ] fun x => deriv (ψ n) (f x) * g x := (hbMem n).coeFn_toLp
  have hbMin (n : ℕ) : IsMinimalRelaxedSlope μ (a n) (b n) :=
    hmin.chain_rule_of_monotone (hLip n) (hzero n) (hC1 n) (hmono n) (b n) (hbRep n)
  have ha : Tendsto a atTop (𝓝 f) := by
    apply Lp.tendsto_of_dominated_convergence (Lp.memLp f).norm
    · intro n
      filter_upwards [haRep n] with x hx
      rw [hx]
      have hh := (hLip n).dist_le_mul (f x) 0
      simpa only [hzero n, dist_zero_right, NNReal.coe_one, one_mul] using hh
    · filter_upwards [ae_all_iff.mpr haRep] with x hx
      simpa only [hx] using hψlim (f x)
  have hb : Tendsto b atTop (𝓝 g) := by
    apply Lp.tendsto_bounded_mul (by norm_num : (0 : ℝ) ≤ 1) hα hαbound
      (Eventually.of_forall fun x => hderivlim (f x)) tendsto_const_nhds b g hbRep
    exact Eventually.of_forall fun x => (one_mul (g x)).symm
  refine ⟨a, b, C, ?_, hbMin, ha, hb, ?_⟩
  · intro n
    exact (haRep n).mono fun x hx => hx ▸ hC n (f x)
  · have hnorm := (continuous_norm.tendsto g).comp hb
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hnorm.pow 2)
    simpa only [(hbMin _).energy_eq, hmin.energy_eq, Function.comp_def] using he
end MeasureTheory
