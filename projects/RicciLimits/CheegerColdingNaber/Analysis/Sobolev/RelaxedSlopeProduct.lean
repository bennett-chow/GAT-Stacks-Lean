/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.BoundedRelaxedRecovery
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitzProduct
import CheegerColdingNaber.Topology.MetricSpace.LipschitzProduct
import CheegerColdingNaber.MeasureTheory.L2BoundedMultiplier

/-! The Leibniz rule for bounded functions with actual relaxed slopes. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Bounded relaxed functions multiply with the exact pointwise Leibniz
majorant. All classes are canonical L2 classes on the original measure, which
need not be finite. -/
theorem IsRelaxedSlope.mul_of_bounded {μ : Measure X} {f g u v : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) (huv : IsRelaxedSlope μ u v)
    {M N : ℝ≥0} (hf : ∀ᵐ x ∂μ, |f x| ≤ M) (hu : ∀ᵐ x ∂μ, |u x| ≤ N)
    (w z : Lp ℝ 2 μ) (hw : w =ᵐ[μ] fun x => f x * u x)
    (hz : z =ᵐ[μ] fun x => |f x| * v x + |u x| * g x) :
    IsRelaxedSlope μ w z := by
  obtain ⟨a, b, F, A, hF, hFM, hFa, hFb, ha, hb⟩ :=
    hfg.exists_bounded_recovery M.coe_nonneg hf
  obtain ⟨c, d, G, B, hG, hGN, hGc, hGd, hc, hd⟩ :=
    huv.exists_bounded_recovery N.coe_nonneg hu
  obtain ⟨s, hs, hsa⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  obtain ⟨t, ht, htc⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hc.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  let q := s ∘ t
  have hq := hs.tendsto_atTop.comp ht.tendsto_atTop
  have hae : ∀ᵐ x ∂μ, Tendsto (fun n => a (q n) x) atTop (𝓝 (f x)) :=
    hsa.mono fun _ hx => hx.comp ht.tendsto_atTop
  have hce : ∀ᵐ x ∂μ, Tendsto (fun n => c (q n) x) atTop (𝓝 (u x)) := htc
  have haM (n : ℕ) : ∀ᵐ x ∂μ, |a (q n) x| ≤ M :=
    (hFa (q n)).mono fun x hx => hx ▸ hFM (q n) x
  have hcN (n : ℕ) : ∀ᵐ x ∂μ, |c (q n) x| ≤ N :=
    (hGc (q n)).mono fun x hx => hx ▸ hGN (q n) x
  have haTop (n : ℕ) : MemLp (a (q n)) ⊤ μ :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) M
      (by simpa only [Real.norm_eq_abs] using haM n)
  have hcTop (n : ℕ) : MemLp (c (q n)) ⊤ μ :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) N
      (by simpa only [Real.norm_eq_abs] using hcN n)
  have hfTop : MemLp f ⊤ μ := memLp_top_of_bound (Lp.aestronglyMeasurable _) M
    (by simpa only [Real.norm_eq_abs] using hf)
  have huTop : MemLp u ⊤ μ := memLp_top_of_bound (Lp.aestronglyMeasurable _) N
    (by simpa only [Real.norm_eq_abs] using hu)
  have hwMem (n : ℕ) : MemLp (fun x => a (q n) x * c (q n) x) 2 μ :=
    (haTop n).fun_mul (Lp.memLp _)
  have hpMem (n : ℕ) : MemLp (fun x => |a (q n) x| * d (q n) x) 2 μ := by
    simpa only [Real.norm_eq_abs] using
      ((haTop n).norm.fun_mul (Lp.memLp (d (q n))) :
        MemLp (fun x => ‖a (q n) x‖ * d (q n) x) 2 μ)
  have hrMem (n : ℕ) : MemLp (fun x => |c (q n) x| * b (q n) x) 2 μ := by
    simpa only [Real.norm_eq_abs] using
      ((hcTop n).norm.fun_mul (Lp.memLp (b (q n))) :
        MemLp (fun x => ‖c (q n) x‖ * b (q n) x) 2 μ)
  have hp0Mem : MemLp (fun x => |f x| * v x) 2 μ := by
    simpa only [Real.norm_eq_abs] using
      (hfTop.norm.fun_mul (Lp.memLp v) : MemLp (fun x => ‖f x‖ * v x) 2 μ)
  have hr0Mem : MemLp (fun x => |u x| * g x) 2 μ := by
    simpa only [Real.norm_eq_abs] using
      (huTop.norm.fun_mul (Lp.memLp g) : MemLp (fun x => ‖u x‖ * g x) 2 μ)
  let W (n : ℕ) : Lp ℝ 2 μ := (hwMem n).toLp _
  let P (n : ℕ) : Lp ℝ 2 μ := (hpMem n).toLp _
  let R (n : ℕ) : Lp ℝ 2 μ := (hrMem n).toLp _
  let p : Lp ℝ 2 μ := hp0Mem.toLp _
  let r : Lp ℝ 2 μ := hr0Mem.toLp _
  have hW : Tendsto W atTop (𝓝 w) :=
    Lp.tendsto_bounded_mul M.coe_nonneg (fun _ => Lp.aestronglyMeasurable _) haM
      hae (hc.comp hq) W w (fun n => (hwMem n).coeFn_toLp) hw
  have hP : Tendsto P atTop (𝓝 p) := by
    apply Lp.tendsto_bounded_mul M.coe_nonneg
      (fun n => continuous_abs.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (a (q n)))) _ _ (hd.comp hq) P p
      (fun n => (hpMem n).coeFn_toLp) hp0Mem.coeFn_toLp
    · intro n
      simpa only [abs_abs] using haM n
    · exact hae.mono fun _ hx => hx.abs
  have hR : Tendsto R atTop (𝓝 r) := by
    apply Lp.tendsto_bounded_mul N.coe_nonneg
      (fun n => continuous_abs.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (c (q n)))) _ _ (hb.comp hq) R r
      (fun n => (hrMem n).coeFn_toLp) hr0Mem.coeFn_toLp
    · intro n
      simpa only [abs_abs] using hcN n
    · exact hce.mono fun _ hx => hx.abs
  have hpr : p + r = z := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add p r, hp0Mem.coeFn_toLp, hr0Mem.coeFn_toLp, hz]
      with x h1 h2 h3 h4
    change p x = |f x| * v x at h2
    change r x = |u x| * g x at h3
    exact h1.trans (by simpa only [Pi.add_apply, h2, h3] using h4.symm)
  have hFG (n : ℕ) : LipschitzWith (N * A (q n) + M * B (q n))
      (fun x => F (q n) x * G (q n) x) :=
    lipschitzWith_mul_of_support_bound (hF (q n)) (hG (q n))
      (fun x => by simpa only [Real.norm_eq_abs] using hFM (q n) x)
      (fun x _ => by simpa only [Real.norm_eq_abs] using hGN (q n) x)
  apply (isRelaxedSlope_iff_exists_sequence μ w z).mpr
  refine ⟨W, fun n => P n + R n, fun n x => F (q n) x * G (q n) x,
    fun n => N * A (q n) + M * B (q n), hFG, ?_, ?_, hW, ?_⟩
  · intro n
    filter_upwards [hFa (q n), hGc (q n), (hwMem n).coeFn_toLp] with x h1 h2 h3
    rw [show W n x = a (q n) x * c (q n) x from h3, h1, h2]
  · intro n
    filter_upwards [Lp.coeFn_add (P n) (R n), (hpMem n).coeFn_toLp,
      (hrMem n).coeFn_toLp, hFa (q n), hGc (q n), hFb (q n), hGd (q n)]
      with x h1 h2 h3 h4 h5 h6 h7
    have hslope := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (pointwiseLipschitz_mul_le (hF (q n)) (hG (q n)) x)
    rw [ENNReal.toReal_ofReal (by positivity)] at hslope
    change (pointwiseLipschitz (fun y => F (q n) y * G (q n) y) x).toReal ≤ _
    rw [h1]
    change _ ≤ P n x + R n x
    rw [show P n x = |a (q n) x| * d (q n) x from h2,
      show R n x = |c (q n) x| * b (q n) x from h3, ← h4, ← h5]
    exact hslope.trans (add_le_add (mul_le_mul_of_nonneg_left h7 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h6 (abs_nonneg _)))
  · rw [← hpr]
    exact hP.add hR
end MeasureTheory
