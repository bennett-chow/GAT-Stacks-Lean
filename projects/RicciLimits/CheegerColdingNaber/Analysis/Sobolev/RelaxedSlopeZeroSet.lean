/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeChainRule
import CheegerColdingNaber.Analysis.Calculus.FlatteningSequence

/-! Removing the slope on a zero level set by actual smooth contractions. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Any relaxed slope may be set to zero on the zero set of its function.
The conclusion is obtained through actual C1 recovery compositions. -/
theorem IsRelaxedSlope.erase_zero_set {μ : Measure X} {f g : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) (z : Lp ℝ 2 μ)
    (hz : z =ᵐ[μ] fun x => if f x = 0 then 0 else g x) : IsRelaxedSlope μ f z := by
  classical
  obtain ⟨ψ, hLip, h0, hC, hlim, hdlim, _⟩ := Real.exists_smooth_contractions_flat_at_zero
  let u (n : ℕ) : Lp ℝ 2 μ := (hLip n).compLp (h0 n) f
  have hu : Tendsto u atTop (𝓝 f) := by
    apply Lp.tendsto_of_dominated_convergence (Lp.memLp f).norm
    · intro n
      filter_upwards [(hLip n).coeFn_compLp (h0 n) f] with x hx
      rw [hx]
      have hb := (hLip n).dist_le_mul (f x) 0
      simpa only [Function.comp_apply, h0, dist_zero_right, NNReal.coe_one, one_mul] using hb
    · filter_upwards [ae_all_iff.mpr (fun n => (hLip n).coeFn_compLp (h0 n) f)] with x hx
      have he : (fun n => u n x) = fun n => ψ n (f x) := funext hx
      rw [he]
      exact hlim (f x)
  let a (n : ℕ) (x : X) : ℝ := |deriv (ψ n) (f x)|
  have ha (n : ℕ) : AEStronglyMeasurable (a n) μ :=
    (contDiff_one_iff_deriv.mp ((hC n).of_le (by simp))).2.abs.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)
  have hb (n : ℕ) : ∀ᵐ x ∂μ, |a n x| ≤ (1 : ℝ) := Eventually.of_forall fun x => by
    simpa only [a, abs_abs, Real.norm_eq_abs, NNReal.coe_one] using
      (norm_deriv_le_of_lipschitz (x₀ := f x) (hLip n))
  have haL (n : ℕ) : MemLp (a n) ⊤ μ := memLp_top_of_bound (ha n) 1
    (by simpa only [Real.norm_eq_abs] using hb n)
  have hvMem (n : ℕ) : MemLp (fun x => a n x * g x) 2 μ := (haL n).fun_mul (Lp.memLp g)
  let v (n : ℕ) : Lp ℝ 2 μ := (hvMem n).toLp _
  have hv : Tendsto v atTop (𝓝 z) := by
    refine Lp.tendsto_bounded_mul (b := fun x => if f x = 0 then 0 else 1)
      (by norm_num : (0 : ℝ) ≤ 1) ha hb ?_
      (tendsto_const_nhds (x := g)) v z (fun n => (hvMem n).coeFn_toLp) ?_
    · exact Eventually.of_forall fun x => by
        have hh := (hdlim (f x)).abs
        by_cases hx : f x = 0
        · simpa only [a, hx, ite_true, abs_zero] using hh
        · simpa only [a, hx, ite_false, abs_one] using hh
    · filter_upwards [hz] with x hx
      rw [hx]
      split_ifs <;> simp
  have hrel (n : ℕ) : IsRelaxedSlope μ (u n) (v n) :=
    hfg.chain_rule (hLip n) (h0 n) ((hC n).of_le (by simp)) (v n) (hvMem n).coeFn_toLp
  exact (isClosed_relaxedSlope_graph μ).mem_of_tendsto (hu.prodMk_nhds hv)
    (Eventually.of_forall hrel)
end MeasureTheory
