/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeComposition
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitzChainRule
import CheegerColdingNaber.MeasureTheory.L2BoundedMultiplier
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The C1 chain rule for actual relaxed slopes on canonical L2 spaces. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- C1 Lipschitz composition transports a relaxed slope with the exact
pointwise derivative coefficient. Fixing zero makes the statement valid for
arbitrary measures. The output slope is specified as an actual L2 class. -/
theorem IsRelaxedSlope.chain_rule {μ : Measure X} {f g : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) {ψ : ℝ → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψ0 : ψ 0 = 0) (hC : ContDiff ℝ 1 ψ)
    (z : Lp ℝ 2 μ) (hz : z =ᵐ[μ] fun x => |deriv ψ (f x)| * g x) :
    IsRelaxedSlope μ (hψ.compLp hψ0 f) z := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hC
  have hbound (t : ℝ) : |deriv ψ t| ≤ K := by
    simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := t) hψ)
  obtain ⟨a, b, F, A, hF, hFa, hFb, ha, hb⟩ :=
    (isRelaxedSlope_iff_exists_sequence μ f g).mp hfg
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  let α (n : ℕ) (x : X) : ℝ := |deriv ψ (a (ns n) x)|
  have hα (n : ℕ) : AEStronglyMeasurable (α n) μ :=
    hc.abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (a (ns n)))
  have hαbound (n : ℕ) : ∀ᵐ x ∂μ, |α n x| ≤ (K : ℝ) :=
    Eventually.of_forall fun x => by simpa only [α, abs_abs] using hbound (a (ns n) x)
  have hαtop (n : ℕ) : MemLp (α n) ⊤ μ := memLp_top_of_bound (hα n) K
    (by simpa only [Real.norm_eq_abs] using hαbound n)
  have hvMem (n : ℕ) : MemLp (fun x => α n x * b (ns n) x) 2 μ :=
    (hαtop n).fun_mul (Lp.memLp (b (ns n)))
  let v (n : ℕ) : Lp ℝ 2 μ := (hvMem n).toLp _
  have hv : Tendsto v atTop (𝓝 z) := by
    apply Lp.tendsto_bounded_mul K.coe_nonneg hα hαbound _ (hb.comp hns.tendsto_atTop)
      v z (fun n => (hvMem n).coeFn_toLp) hz
    filter_upwards [hae] with x hx
    exact (hc.abs.tendsto (f x)).comp hx
  apply (isRelaxedSlope_iff_exists_sequence μ _ _).mpr
  refine ⟨fun n => hψ.compLp hψ0 (a (ns n)), v, fun n => ψ ∘ F (ns n),
    fun n => K * A (ns n), fun n => hψ.comp (hF (ns n)), ?_, ?_,
    (hψ.continuous_compLp hψ0).continuousAt.tendsto.comp (ha.comp hns.tendsto_atTop), hv⟩
  · intro n
    filter_upwards [hψ.coeFn_compLp hψ0 (a (ns n)), hFa (ns n)] with x hx hy
    simpa only [Function.comp_apply, hy] using hx.symm
  · intro n
    filter_upwards [hFa (ns n), hFb (ns n), (hvMem n).coeFn_toLp] with x h1 h2 h3
    change v n x = α n x * b (ns n) x at h3
    have hs := (hd (F (ns n) x)).hasDerivAt.pointwiseLipschitz_comp_le (hF (ns n))
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
    rw [ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)] at hr
    rw [h3]
    change _ ≤ |deriv ψ (a (ns n) x)| * b (ns n) x
    rw [← h1]
    exact hr.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
end MeasureTheory
