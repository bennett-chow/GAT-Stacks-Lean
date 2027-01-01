/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlope
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitzGluing
import CheegerColdingNaber.Topology.MetricSpace.LipschitzProduct
import Mathlib.MeasureTheory.Function.Holder

/-! Lipschitz cutoff mixtures of relaxed slopes on compact metric spaces. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A Lipschitz cutoff glues two relaxed pairs, with the actual mismatch term.
The output L2 classes are tied to their pointwise formulas almost everywhere. -/
theorem IsRelaxedSlope.cutoff_mix {μ : Measure X} {f g u v : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) (huv : IsRelaxedSlope μ u v)
    {χ : X → ℝ} {D : ℝ≥0} (hχ : LipschitzWith D χ)
    (hχ01 : ∀ x, χ x ∈ Icc 0 1)
    (w z : Lp ℝ 2 μ)
    (hw : w =ᵐ[μ] fun x => χ x * f x + (1 - χ x) * u x)
    (hz : z =ᵐ[μ] fun x => χ x * g x + (1 - χ x) * v x + (D : ℝ) * |f x - u x|) :
    IsRelaxedSlope μ w z := by
  have hχmem : MemLp χ ⊤ μ := memLp_top_of_bound hχ.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]
      exact (hχ01 x).2)
  have hψmem : MemLp (fun x => 1 - χ x) ⊤ μ := memLp_top_of_bound
    (continuous_const.sub hχ.continuous).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχ01 x).2)]
      linarith [(hχ01 x).1])
  let B := (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := B (hχmem.toLp χ)
  let Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := B (hψmem.toLp (fun x => 1 - χ x))
  have hAbs : LipschitzWith 1 (fun t : ℝ => |t|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  let absLp : Lp ℝ 2 μ → Lp ℝ 2 μ := LipschitzWith.compLp hAbs (abs_zero)
  have hT (a : Lp ℝ 2 μ) : T a =ᵐ[μ] fun x => χ x * a x := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hχmem.toLp χ) a,
      hχmem.coeFn_toLp] with x hx hy
    exact hx.trans (by simp only [ContinuousLinearMap.mul_apply', hy])
  have hQ (a : Lp ℝ 2 μ) : Q a =ᵐ[μ] fun x => (1 - χ x) * a x := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
      (hψmem.toLp (fun x => 1 - χ x)) a,
      hψmem.coeFn_toLp] with x hx hy
    exact hx.trans (by simp only [ContinuousLinearMap.mul_apply', hy])
  have habs (a : Lp ℝ 2 μ) : absLp a =ᵐ[μ] fun x => |a x| :=
    hAbs.coeFn_compLp abs_zero a
  have hrepW : T f + Q u = w := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (T f) (Q u), hT f, hQ u, hw] with x h1 h2 h3 h4
    simp only [h1, Pi.add_apply, h2, h3, h4]
  have hrepZ : T g + Q v + (D : ℝ) • absLp (f - u) = z := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (T g + Q v) ((D : ℝ) • absLp (f - u)),
      Lp.coeFn_add (T g) (Q v), hT g, hQ v, Lp.coeFn_smul (D : ℝ) (absLp (f - u)),
      habs (f - u), Lp.coeFn_sub f u, hz] with x h1 h2 h3 h4 h5 h6 h7 h8
    simp only [h1, h2, Pi.add_apply, h3, h4, h5, Pi.smul_apply, smul_eq_mul,
      h6, h7, Pi.sub_apply, h8]
  obtain ⟨a, b, F, A, hF, hFa, hFb, ha, hb⟩ :=
    (isRelaxedSlope_iff_exists_sequence μ f g).mp hfg
  obtain ⟨c, d, G, C, hG, hGc, hGd, hc, hd⟩ :=
    (isRelaxedSlope_iff_exists_sequence μ u v).mp huv
  have hmix (i : ℕ) := exists_lipschitz_cutoff_mix (hF i) (hG i) hχ hχ01
  choose K hK using hmix
  apply (isRelaxedSlope_iff_exists_sequence μ w z).mpr
  refine ⟨fun i => T (a i) + Q (c i),
    fun i => T (b i) + Q (d i) + (D : ℝ) • absLp (a i - c i),
    fun i x => G i x + χ x * (F i x - G i x), K, hK, ?_, ?_, ?_, ?_⟩
  · intro i
    filter_upwards [Lp.coeFn_add (T (a i)) (Q (c i)), hT (a i), hQ (c i), hFa i, hGc i]
      with x h1 h2 h3 h4 h5
    simp only [h1, Pi.add_apply, h2, h3, ← h4, ← h5]
    ring
  · intro i
    filter_upwards [Lp.coeFn_add (T (b i) + Q (d i)) ((D : ℝ) • absLp (a i - c i)),
      Lp.coeFn_add (T (b i)) (Q (d i)), hT (b i), hQ (d i),
      Lp.coeFn_smul (D : ℝ) (absLp (a i - c i)), habs (a i - c i),
      Lp.coeFn_sub (a i) (c i), hFb i, hGd i, hFa i, hGc i]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have hs := pointwiseLipschitz_cutoff_mix_le (hF i) (hG i) hχ x (hχ01 x)
    have hn : 0 ≤ χ x * (pointwiseLipschitz (F i) x).toReal +
        (1 - χ x) * (pointwiseLipschitz (G i) x).toReal + (D : ℝ) * |F i x - G i x| := by
      exact add_nonneg (add_nonneg (mul_nonneg (hχ01 x).1 ENNReal.toReal_nonneg)
        (mul_nonneg (sub_nonneg.mpr (hχ01 x).2) ENNReal.toReal_nonneg))
        (mul_nonneg D.coe_nonneg (abs_nonneg _))
    have hsreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
    rw [ENNReal.toReal_ofReal hn] at hsreal
    simp only [h1, h2, Pi.add_apply, h3, h4, h5, Pi.smul_apply, smul_eq_mul,
      h6, h7, Pi.sub_apply, ← h10, ← h11]
    exact hsreal.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h8 (hχ01 x).1)
      (mul_le_mul_of_nonneg_left h9 (sub_nonneg.mpr (hχ01 x).2))) le_rfl)
  · rw [← hrepW]
    exact ((T.continuous.tendsto f).comp ha).add ((Q.continuous.tendsto u).comp hc)
  · rw [← hrepZ]
    exact (((T.continuous.tendsto g).comp hb).add ((Q.continuous.tendsto v).comp hd)).add
      ((((hAbs.continuous_compLp abs_zero).tendsto (f - u)).comp
        (ha.sub hc)).const_smul (D : ℝ))
/-- Cutoff mixtures of two relaxed slopes of the same function need no
mismatch term. -/
theorem IsRelaxedSlope.cutoff_mix_same {μ : Measure X} {f g h : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) (hfh : IsRelaxedSlope μ f h)
    {χ : X → ℝ} {D : ℝ≥0} (hχ : LipschitzWith D χ)
    (hχ01 : ∀ x, χ x ∈ Icc 0 1) (z : Lp ℝ 2 μ)
    (hz : z =ᵐ[μ] fun x => χ x * g x + (1 - χ x) * h x) :
    IsRelaxedSlope μ f z := by
  apply hfg.cutoff_mix hfh hχ hχ01 f z
  · exact Eventually.of_forall fun x => by ring
  · simpa only [sub_self, abs_zero, mul_zero, add_zero] using hz
end MeasureTheory
