/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedEnergyAlgebra
import Mathlib.Analysis.Real.Sqrt

/-! Quadratic relaxed energy on a finite coordinate span with proved unit minima. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
namespace MeasureTheory
variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [Fintype ι]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Unit-direction minimum data determine every direction, including the zero
vector, in a finite family of canonical L2 functions. -/
theorem isMinimalRelaxedSlope_sum_of_unit (F : ι → Lp ℝ 2 μ)
    (hunit : ∀ c : ι → ℝ, (∑ j, c j ^ 2) = 1 →
      IsMinimalRelaxedSlope μ (∑ j, c j • F j)
        ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    (c : ι → ℝ) : IsMinimalRelaxedSlope μ (∑ j, c j • F j)
      ((memLp_const (Real.sqrt (∑ j, c j ^ 2))).toLp
        (fun _ : X => Real.sqrt (∑ j, c j ^ 2))) := by
  classical
  by_cases hc : ∀ j, c j = 0
  · simp only [hc, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero,
      Real.sqrt_zero, zero_smul]
    change IsMinimalRelaxedSlope μ 0 ((memLp_const (0 : ℝ)).toLp (0 : X → ℝ))
    rw [MemLp.toLp_zero]
    exact isMinimalRelaxedSlope_zero μ
  push Not at hc
  obtain ⟨j, hj⟩ := hc
  have ht : 0 < ∑ l, c l ^ 2 := (sq_pos_of_ne_zero hj).trans_le
    (Finset.single_le_sum (fun l _ => sq_nonneg (c l)) (Finset.mem_univ j))
  let a := Real.sqrt (∑ l, c l ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have ha2 : a ^ 2 = ∑ l, c l ^ 2 := Real.sq_sqrt ht.le
  let d (j : ι) := c j / a
  have hd : (∑ j, d j ^ 2) = 1 := by
    simp only [d, div_pow, ← Finset.sum_div, ← ha2]
    exact div_self (pow_ne_zero 2 ha.ne')
  have heq : a • (∑ j, d j • F j) = ∑ j, c j • F j := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    dsimp only [d]
    field_simp
  have heqg : a • ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))) =
      ((memLp_const a).toLp (fun _ : X => a) : Lp ℝ 2 μ) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (μ := μ) (p := 2) a
      ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))),
      (memLp_const (1 : ℝ)).coeFn_toLp (μ := μ) (p := 2),
      (memLp_const a).coeFn_toLp (μ := μ) (p := 2)] with x h1 h2 h3
    simp only [h1, Pi.smul_apply, smul_eq_mul, h2, h3, mul_one]
  simpa only [abs_of_pos ha, heq, heqg] using (hunit d hd).smul a

/-- The unhalved relaxed energy on the coordinate span is its Euclidean
coefficient energy times the total mass. This is a restricted quadraticity
statement; it asserts no parallelogram identity for arbitrary Sobolev functions. -/
theorem relaxedSlopeEnergy_sum_of_unit (F : ι → Lp ℝ 2 μ)
    (hunit : ∀ c : ι → ℝ, (∑ j, c j ^ 2) = 1 →
      IsMinimalRelaxedSlope μ (∑ j, c j • F j)
        ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    (c : ι → ℝ) : relaxedSlopeEnergy μ (∑ j, c j • F j) =
      ENNReal.ofReal ((∑ j, c j ^ 2) * μ.real univ) := by
  rw [(isMinimalRelaxedSlope_sum_of_unit F hunit c).energy_eq, Lp.norm_sq_eq_integral_sq]
  congr 1
  calc
    (∫ x, ((memLp_const (Real.sqrt (∑ j, c j ^ 2))).toLp
        (fun _ : X => Real.sqrt (∑ j, c j ^ 2)) x) ^ 2 ∂μ) =
        ∫ _ : X, (∑ j, c j ^ 2) ∂μ := integral_congr_ae
      (((memLp_const (Real.sqrt (∑ j, c j ^ 2))).coeFn_toLp (μ := μ) (p := 2)).mono fun x hx => by
        dsimp only at hx ⊢
        rw [hx, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (c j))])
    _ = _ := by simp only [integral_const, smul_eq_mul, mul_comm]
/-- Every minimal slope on the coordinate span has constant squared density,
so its energy on an arbitrary measured subset is the coefficient norm squared
times that subset's mass. -/
theorem IsMinimalRelaxedSlope.integral_sq_eq_of_unit
    (F : ι → Lp ℝ 2 μ)
    (hunit : ∀ c : ι → ℝ, (∑ j, c j ^ 2) = 1 →
      IsMinimalRelaxedSlope μ (∑ j, c j • F j)
        ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    (c : ι → ℝ) {g : Lp ℝ 2 μ}
    (hg : IsMinimalRelaxedSlope μ (∑ j, c j • F j) g) (s : Set X) :
    (∫ x in s, g x ^ 2 ∂μ) = (∑ j, c j ^ 2) * μ.real s := by
  have hstd := isMinimalRelaxedSlope_sum_of_unit F hunit c
  let d : relaxedSlopeDomain μ := ⟨∑ j, c j • F j, ⟨g, hg.1⟩⟩
  have heq := (hg.eq_minimalRelaxedSlope (f := d)).trans
    (hstd.eq_minimalRelaxedSlope (f := d)).symm
  rw [heq]
  calc
    (∫ x in s, ((memLp_const (Real.sqrt (∑ j, c j ^ 2))).toLp
        (fun _ : X => Real.sqrt (∑ j, c j ^ 2)) x) ^ 2 ∂μ) =
        ∫ _ : X in s, (∑ j, c j ^ 2) ∂μ := integral_congr_ae
      (ae_restrict_of_ae
        (((memLp_const (Real.sqrt (∑ j, c j ^ 2))).coeFn_toLp (μ := μ) (p := 2)).mono
        fun x hx => by
          dsimp only at hx ⊢
          rw [hx, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (c j))]))
    _ = _ := by simp only [integral_const, smul_eq_mul, mul_comm,
      measureReal_def, Measure.restrict_apply_univ]

/-- Local polarization on this proved coordinate span gives the Euclidean
coefficient inner product times local mass. -/
theorem integral_relaxed_coordinate_polarization
    (F : ι → Lp ℝ 2 μ)
    (hunit : ∀ c : ι → ℝ, (∑ j, c j ^ 2) = 1 →
      IsMinimalRelaxedSlope μ (∑ j, c j • F j)
        ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    (c d : ι → ℝ) {gplus gminus : Lp ℝ 2 μ}
    (hp : IsMinimalRelaxedSlope μ (∑ j, (c j + d j) • F j) gplus)
    (hm : IsMinimalRelaxedSlope μ (∑ j, (c j - d j) • F j) gminus) (s : Set X) :
    ((∫ x in s, gplus x ^ 2 ∂μ) - (∫ x in s, gminus x ^ 2 ∂μ)) / 4 =
      (∑ j, c j * d j) * μ.real s := by
  rw [hp.integral_sq_eq_of_unit F hunit (fun j => c j + d j),
    hm.integral_sq_eq_of_unit F hunit (fun j => c j - d j), ← sub_mul]
  have he : (∑ j, (c j + d j) ^ 2) - (∑ j, (c j - d j) ^ 2) =
      4 * ∑ j, c j * d j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  ring
end MeasureTheory
