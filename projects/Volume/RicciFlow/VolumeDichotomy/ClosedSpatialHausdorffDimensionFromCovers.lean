/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Hausdorff dimension of spatial sets with arbitrarily small covering exponents -/
noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
namespace RicciFlow.VolumeDichotomy

/-- Uniform small-scale counts bound the Hausdorff measure in the very same exponent.
No measurability of the covered set or its intersection with chart boundaries is required. -/
theorem hausdorffMeasure_le_of_spatial_ball_counts
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (B : Set X) (d : ℝ≥0) {K R₀ : ℝ} (hR : 0 < R₀)
    (cover : ∀ R, 0 < R → R < R₀ → ∃ C : Finset X,
      (B ⊆ ⋃ x ∈ C, closedBall x R) ∧ (C.card : ℝ) ≤ K * R ^ (-(d : ℝ))) :
    hausdorffMeasure (d : ℝ) B ≤ ENNReal.ofReal (K * 2 ^ (d : ℝ)) := by
  classical
  let r (i : ℕ) := (R₀/2) * (1/((i:ℝ)+1))
  have hr (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  have small (i : ℕ) : r i < R₀ := by
    have le : 1 / ((i : ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
      linarith only [Nat.cast_nonneg (α := ℝ) i])
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity : 0 ≤ R₀/2) le) (half_lt_self hR)
  choose C inc card using fun i => cover (r i) (hr i) (small i)
  let U (i : ℕ) (z : C i) := closedBall z.val (r i)
  have van : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R₀/2)
  have diam (i : ℕ) (z : C i) : Metric.ediam (U i z) ≤ ENNReal.ofReal (2*r i) := by
    apply Metric.ediam_le_of_forall_dist_le
    intro x hx y hy
    change dist x z.val ≤ r i at hx
    change dist y z.val ≤ r i at hy
    exact (dist_triangle_right x y z.val).trans (by linarith)
  have L := hausdorffMeasure_le_liminf_sum (d : ℝ) B (fun i => ENNReal.ofReal (2*r i))
    (by simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (van.const_mul 2)) U
    (.of_forall diam) (.of_forall fun i x hx => by
      obtain ⟨z,hz,hit⟩ := mem_iUnion₂.mp (inc i hx)
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,hit⟩)
  apply L.trans
  apply liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro i
  calc
    ∑ z : C i, Metric.ediam (U i z) ^ (d : ℝ) ≤
        ∑ _ : C i, (ENNReal.ofReal (2*r i)) ^ (d : ℝ) :=
      Finset.sum_le_sum fun z _ => ENNReal.rpow_le_rpow (diam i z) d.coe_nonneg
    _ = ENNReal.ofReal (((C i).card : ℝ) * (2*r i) ^ (d : ℝ)) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_pos (mul_pos two_pos (hr i))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (calc
      _ ≤ (K * (r i) ^ (-(d : ℝ))) * (2 * r i) ^ (d : ℝ) :=
        mul_le_mul_of_nonneg_right (card i) (by positivity)
      _ = K * 2 ^ (d : ℝ) := by
        rw [Real.mul_rpow zero_le_two (hr i).le,Real.rpow_neg (hr i).le]
        field_simp [(Real.rpow_pos_of_pos (hr i) (d : ℝ)).ne'])

/-- Covering bounds on each bounded part, for all positive exponents, give zero
Hausdorff dimension on the whole model set. -/
theorem dimH_eq_zero_of_local_spatial_ball_counts
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (o : X) (B : Set X)
    (cover : ∀ (k : ℕ) (d : ℝ≥0), 0 < d → ∃ K > (0 : ℝ), ∃ R₀ > (0 : ℝ),
      ∀ R, 0 < R → R < R₀ → ∃ C : Finset X, (closedBall o (k : ℝ) ∩ B ⊆
        ⋃ z ∈ C, closedBall z R) ∧ (C.card : ℝ) ≤ K * R ^ (-(d : ℝ))) : dimH B = 0 := by
  let S (k : ℕ) := closedBall o (k : ℝ) ∩ B
  have exhausted : B ⊆ ⋃ k, S k := by
    intro x hx
    obtain ⟨k,hk⟩ := exists_nat_ge (dist x o)
    exact mem_iUnion.mpr ⟨k,hk,hx⟩
  apply bot_unique
  refine (dimH_mono exhausted).trans ?_
  rw [dimH_iUnion]
  apply iSup_le
  intro k
  apply dimH_le
  intro d hd
  by_cases pos : 0 < d
  · obtain ⟨K,_,R₀,hR,small⟩ := cover k d pos
    exact False.elim ((ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hausdorffMeasure_le_of_spatial_ball_counts (S k) d hR small)) hd)
  · simp [nonpos_iff_eq_zero.mp (le_of_not_gt pos)]

end RicciFlow.VolumeDichotomy
