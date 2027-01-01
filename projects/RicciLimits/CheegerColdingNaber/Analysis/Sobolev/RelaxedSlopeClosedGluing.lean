/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeGluing
import CheegerColdingNaber.MeasureTheory.L2DominatedConvergence
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Analysis.SpecificLimits.Basic

/-! Closed-set selectors of relaxed slopes, obtained from Lipschitz collars. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Two relaxed slopes of one function may be selected on a closed set and its
complement. The selected L2 representative is specified almost everywhere. -/
theorem IsRelaxedSlope.piecewise_isClosed {μ : Measure X} {f g h : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) (hfh : IsRelaxedSlope μ f h)
    {K : Set X} (hK : IsClosed K) (z : Lp ℝ 2 μ)
    (hz : z =ᵐ[μ] fun x => K.indicator g x + Kᶜ.indicator h x) : IsRelaxedSlope μ f z := by
  classical
  let δ (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hδ (i : ℕ) : 0 < δ i := by dsimp only [δ]; positivity
  let χ (i : ℕ) (x : X) : ℝ := thickenedIndicator (hδ i) K x
  have hχ (i : ℕ) : LipschitzWith (δ i).toNNReal⁻¹ (χ i) :=
    lipschitzWith_thickenedIndicator (hδ i) K
  have hχ01 (i : ℕ) (x : X) : χ i x ∈ Icc 0 1 :=
    ⟨(thickenedIndicator (hδ i) K x).coe_nonneg,
      by exact_mod_cast thickenedIndicator_le_one (hδ i) K x⟩
  have hχmem (i : ℕ) : MemLp (χ i) ⊤ μ := memLp_top_of_bound
    (hχ i).continuous.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 i x).1]
      exact (hχ01 i x).2)
  have hψmem (i : ℕ) : MemLp (fun x => 1 - χ i x) ⊤ μ := memLp_top_of_bound
    (continuous_const.sub (hχ i).continuous).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχ01 i x).2)]
      linarith [(hχ01 i x).1])
  let F (i : ℕ) (x : X) : ℝ := χ i x * g x + (1 - χ i x) * h x
  have hF (i : ℕ) : MemLp (F i) 2 μ :=
    ((hχmem i).fun_mul (Lp.memLp g)).add ((hψmem i).fun_mul (Lp.memLp h))
  let v (i : ℕ) : Lp ℝ 2 μ := (hF i).toLp (F i)
  have hv (i : ℕ) : IsRelaxedSlope μ f (v i) :=
    hfg.cutoff_mix_same hfh (hχ i) (hχ01 i) (v i) (hF i).coeFn_toLp
  have hχlim (x : X) : Tendsto (fun i => χ i x) atTop (𝓝 (if x ∈ K then 1 else 0)) := by
    have ht := (tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure
      hδ tendsto_one_div_add_atTop_nhds_zero_nat K)) x
    have hc := NNReal.continuous_coe.continuousAt.tendsto.comp ht
    by_cases hx : x ∈ K
    · simpa [χ, Function.comp_def, hK.closure_eq, hx] using hc
    · simpa [χ, Function.comp_def, hK.closure_eq, hx] using hc
  have hvlim : Tendsto v atTop (𝓝 z) := by
    apply Lp.tendsto_of_dominated_convergence
      ((Lp.memLp g).add (Lp.memLp h))
    · intro i
      filter_upwards [(hF i).coeFn_toLp, hfg.ae_nonneg, hfh.ae_nonneg] with x hx hg hh
      rw [hx]
      change ‖χ i x * g x + (1 - χ i x) * h x‖ ≤ g x + h x
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg
        (mul_nonneg (hχ01 i x).1 hg) (mul_nonneg (sub_nonneg.mpr (hχ01 i x).2) hh))]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hχ01 i x).2) hg,
        mul_nonneg (hχ01 i x).1 hh]
    · filter_upwards [ae_all_iff.mpr (fun i => (hF i).coeFn_toLp), hz] with x hx hz'
      have ht := ((hχlim x).mul_const (g x)).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub (hχlim x)).mul_const (h x))
      have heq : (fun i => v i x) = fun i => χ i x * g x + (1 - χ i x) * h x :=
        funext hx
      rw [heq, hz']
      by_cases hmem : x ∈ K
      · simpa [hmem] using ht
      · simpa [hmem] using ht
  exact (isClosed_convex_relaxedSlopes μ f).1.mem_of_tendsto hvlim (Eventually.of_forall hv)
end MeasureTheory
