/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.AmbientPortmanteau
import RicciFlow.MeasureTheory.MetricVariance

/-! # Variance bounds pass to primal `W₁` limits in arbitrary Borel metric ambients

Generic support for `RowBridgeLimitVarianceStatement` (`RowBridgeLimitChildren.lean`). In a
metric space with its Borel structure, with no completeness or separability, the truncated
variance `∫∫ min(d, M)² dβ dβ` is at most `Var(α) + 4M · W₁(α, β)`: the truncated squared
distance is `2M`-Lipschitz in each variable, and a test increasing by at most `L` times the
distance changes its integral by at most `L · W₁` (`lintegral_le_lintegral_add_mul_
wassersteinOnePrimal`, proved through couplings). The full variance is the supremum of the
truncated ones (monotone convergence). The truncated variance is invariant under isometric
pushforward. No product measurability of the distance is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.ProbabilityMeasure Filter
open scoped ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure.RowBridgeLimitVariance

variable {Z : Type*} [MetricSpace Z]

/-- The truncated squared distance `min(d(x, y), M)²`. -/
def truncSq (M : ℕ) (x y : Z) : ℝ≥0∞ := ENNReal.ofReal (min (dist x y) M ^ 2)

theorem truncSq_comm (M : ℕ) (x y : Z) : truncSq M x y = truncSq M y x := by
  simp only [truncSq, dist_comm]

theorem continuous_truncSq_left (M : ℕ) (y : Z) : Continuous fun x => truncSq M x y :=
  ENNReal.continuous_ofReal.comp
    (((continuous_id.dist continuous_const).min continuous_const).pow 2)

theorem continuous_truncSq_right (M : ℕ) (x : Z) : Continuous fun y => truncSq M x y := by
  simpa only [truncSq_comm M x] using continuous_truncSq_left M x

private theorem sq_le_sq_add_of_sub_le {a b d M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M)
    (hbM : b ≤ M) (hd : 0 ≤ d) (hba : b - a ≤ d) : b ^ 2 ≤ a ^ 2 + 2 * M * d := by
  nlinarith [mul_le_mul_of_nonneg_right hba (add_nonneg ha hb),
    mul_le_mul_of_nonneg_left (show a + b ≤ 2 * M by linarith) hd]

/-- The truncated squared distance is `2M`-Lipschitz in its first variable. -/
theorem truncSq_le_add (M : ℕ) (x x' y : Z) :
    truncSq M x' y ≤ truncSq M x y + ((2 * M : ℕ) : ℝ≥0) * edist x x' := by
  have hab : |min (dist x' y) (M : ℝ) - min (dist x y) M| ≤ dist x x' := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    rw [max_eq_left (abs_nonneg _), dist_comm x x']
    exact abs_dist_sub_le x' x y
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hsq := sq_le_sq_add_of_sub_le (le_min dist_nonneg hM) (le_min dist_nonneg hM)
    (min_le_right _ _) (min_le_right _ _) dist_nonneg ((le_abs_self _).trans hab)
  unfold truncSq
  calc ENNReal.ofReal (min (dist x' y) M ^ 2)
      ≤ ENNReal.ofReal (min (dist x y) M ^ 2 + 2 * M * dist x x') :=
        ENNReal.ofReal_le_ofReal hsq
    _ = _ := by
      rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity), ENNReal.ofReal_mul (by positivity),
        edist_dist]
      congr 2
      rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl

theorem truncSq_le_edist_sq (M : ℕ) (x y : Z) : truncSq M x y ≤ edist x y ^ 2 := by
  unfold truncSq
  rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (le_min dist_nonneg (Nat.cast_nonneg M)) (min_le_left _ _) 2)

theorem truncSq_le_sq (M : ℕ) (x y : Z) : truncSq M x y ≤ ENNReal.ofReal ((M : ℝ) ^ 2) :=
  ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (le_min dist_nonneg (Nat.cast_nonneg M)) (min_le_right _ _) 2)

theorem truncSq_mono (x y : Z) : Monotone fun M : ℕ => truncSq M x y := by
  intro M M' hMM'
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_min dist_nonneg (Nat.cast_nonneg M))
    (min_le_min_left _ (by exact_mod_cast hMM')) 2)

theorem iSup_truncSq (x y : Z) : edist x y ^ 2 ≤ ⨆ M : ℕ, truncSq M x y := by
  refine le_iSup_of_le ⌈dist x y⌉₊ ?_
  unfold truncSq
  rw [min_eq_left (Nat.le_ceil _), ENNReal.ofReal_pow dist_nonneg, ← edist_dist]

variable [MeasurableSpace Z] [BorelSpace Z]

/-- The inner truncated integral `x ↦ ∫ min(d(x, y), M)² dμ(y)`. -/
def innerTrunc (M : ℕ) (μ : Measure Z) (x : Z) : ℝ≥0∞ := ∫⁻ y, truncSq M x y ∂μ

/-- The truncated variance `∫∫ min(d, M)² dμ dμ`. -/
def truncVariance (M : ℕ) (μ : Measure Z) : ℝ≥0∞ := ∫⁻ x, innerTrunc M μ x ∂μ

omit [BorelSpace Z] in
theorem innerTrunc_le_add (M : ℕ) (μ : Measure Z) [IsProbabilityMeasure μ] (x x' : Z) :
    innerTrunc M μ x' ≤ innerTrunc M μ x + ((2 * M : ℕ) : ℝ≥0) * edist x x' := by
  unfold innerTrunc
  calc ∫⁻ y, truncSq M x' y ∂μ
      ≤ ∫⁻ y, (truncSq M x y + ((2 * M : ℕ) : ℝ≥0) * edist x x') ∂μ :=
        lintegral_mono fun y => truncSq_le_add M x x' y
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

omit [BorelSpace Z] in
theorem innerTrunc_le (M : ℕ) (μ : Measure Z) [IsProbabilityMeasure μ] (x : Z) :
    innerTrunc M μ x ≤ ENNReal.ofReal ((M : ℝ) ^ 2) := by
  unfold innerTrunc
  calc ∫⁻ y, truncSq M x y ∂μ ≤ ∫⁻ _, ENNReal.ofReal ((M : ℝ) ^ 2) ∂μ :=
        lintegral_mono fun y => truncSq_le_sq M x y
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem measurable_innerTrunc (M : ℕ) (μ : Measure Z) [IsProbabilityMeasure μ] :
    Measurable (innerTrunc M μ) := by
  have hfin (x : Z) : innerTrunc M μ x ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (innerTrunc_le M μ x)
  have hlip : LipschitzWith ((2 * M : ℕ) : ℝ≥0) fun x => (innerTrunc M μ x).toReal := by
    refine LipschitzWith.of_le_add_mul _ fun x y => ?_
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfin y, ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)⟩)
      (innerTrunc_le_add M μ y x)
    rwa [ENNReal.toReal_add (hfin y) (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
      dist_comm y x] at h
  have heq : innerTrunc M μ = fun x => ENNReal.ofReal (innerTrunc M μ x).toReal :=
    funext fun x => (ENNReal.ofReal_toReal (hfin x)).symm
  rw [heq]
  exact ENNReal.measurable_ofReal.comp hlip.continuous.measurable

/-- **The truncated variance under primal transport**:
`∫∫ min(d, M)² dβ dβ ≤ ∫∫ min(d, M)² dα dα + 4M · W₁(α, β)`, in any Borel metric space. -/
theorem truncVariance_le_add (M : ℕ) (α β : ProbabilityMeasure Z) :
    truncVariance M (β : Measure Z) ≤ truncVariance M (α : Measure Z) +
      ((2 * M : ℕ) : ℝ≥0) * wassersteinOnePrimal α β +
      ((2 * M : ℕ) : ℝ≥0) * wassersteinOnePrimal α β := by
  set c : ℝ≥0∞ := ((2 * M : ℕ) : ℝ≥0) * wassersteinOnePrimal α β
  have hin (x : Z) : innerTrunc M (β : Measure Z) x ≤ innerTrunc M (α : Measure Z) x + c :=
    lintegral_le_lintegral_add_mul_wassersteinOnePrimal α β
      (continuous_truncSq_right M x).measurable fun y y' => by
        rw [truncSq_comm M x y', truncSq_comm M x y]
        exact truncSq_le_add M y y' x
  have hout := lintegral_le_lintegral_add_mul_wassersteinOnePrimal α β
    (measurable_innerTrunc M (α : Measure Z)) (innerTrunc_le_add M (α : Measure Z))
  unfold truncVariance
  calc ∫⁻ x, innerTrunc M (β : Measure Z) x ∂(β : Measure Z)
      ≤ ∫⁻ x, (innerTrunc M (α : Measure Z) x + c) ∂(β : Measure Z) := lintegral_mono hin
    _ = ∫⁻ x, innerTrunc M (α : Measure Z) x ∂(β : Measure Z) + c := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add hout le_rfl

omit [BorelSpace Z] in
theorem truncVariance_le_metricVariance (M : ℕ) (μ : Measure Z) :
    truncVariance M μ ≤ metricVariance μ μ :=
  lintegral_mono fun x => lintegral_mono fun y => truncSq_le_edist_sq M x y

/-- The variance is at most any common bound of the truncated variances. -/
theorem metricVariance_le_of_truncVariance_le (μ : Measure Z) [IsProbabilityMeasure μ]
    {B : ℝ≥0∞} (h : ∀ M, truncVariance M μ ≤ B) : metricVariance μ μ ≤ B := by
  have hin (x : Z) : ∫⁻ y, edist x y ^ 2 ∂μ ≤ ⨆ M : ℕ, innerTrunc M μ x := by
    calc ∫⁻ y, edist x y ^ 2 ∂μ ≤ ∫⁻ y, ⨆ M : ℕ, truncSq M x y ∂μ :=
          lintegral_mono fun y => iSup_truncSq x y
      _ = _ := lintegral_iSup (fun M => (continuous_truncSq_right M x).measurable)
          fun M M' h y => truncSq_mono x y h
  calc metricVariance μ μ ≤ ∫⁻ x, ⨆ M : ℕ, innerTrunc M μ x ∂μ := lintegral_mono hin
    _ = ⨆ M : ℕ, truncVariance M μ :=
        lintegral_iSup (fun M => measurable_innerTrunc M μ)
          fun M M' h x => lintegral_mono fun y => truncSq_mono x y h
    _ ≤ B := iSup_le h

/-- Isometric pushforward preserves the truncated variance. -/
theorem truncVariance_map_isometry {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (M : ℕ) (ρ : ProbabilityMeasure X) {e : X → Z} (he : Isometry e) :
    truncVariance M ((ρ.map e : ProbabilityMeasure Z) : Measure Z) =
      truncVariance M (ρ : Measure X) := by
  have hm : Measurable e := he.continuous.measurable
  unfold truncVariance
  rw [ProbabilityMeasure.toMeasure_map]
  have : IsProbabilityMeasure ((ρ : Measure X).map e) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [lintegral_map (measurable_innerTrunc M _) hm]
  refine lintegral_congr fun x => ?_
  unfold innerTrunc
  rw [lintegral_map (continuous_truncSq_right M _).measurable hm]
  simp only [truncSq, he.dist_eq]

end RicciFlow.Bamler.Structure.RowBridgeLimitVariance
