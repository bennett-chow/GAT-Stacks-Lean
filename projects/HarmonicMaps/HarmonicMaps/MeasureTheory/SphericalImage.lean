/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.SphericalHausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Spherical image bounds from buffered ambient ball covers

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace LipschitzOnWith

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]

/-- A Lipschitz map on an ambient neighborhood controls the image mass of
a set with a fixed buffer inside that neighborhood. The original ambient
ball centers are retained, including centers outside the set itself. -/
theorem measure_image_le_mul_sphericalHausdorffMeasure_of_ball_subset
    {f : E → F} {T S : Set E} {K : ℝ≥0} (hf : LipschitzOnWith K f T)
    (hK : 0 < K) (μ : Measure F) (k : ℕ) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hct : c ≠ (⊤ : ℝ≥0∞)) {R : ℝ} (hR : 0 < R)
    (hbuffer : ∀ x ∈ S, ball x R ⊆ T)
    (hball : ∀ y : F, ∀ r : ℝ, 0 < r → r ≤ (K : ℝ) * R →
      μ (ball y r) ≤ c * ENNReal.ofReal r ^ k) :
    μ (f '' S) ≤ c * (K : ℝ≥0∞) ^ k *
      (Measure.sphericalHausdorffMeasure k : Measure E) S := by
  let D : ℝ≥0∞ := c * (K : ℝ≥0∞) ^ k
  have hD₀ : D ≠ 0 := mul_ne_zero hc₀ (pow_ne_zero _ (by exact_mod_cast hK.ne'))
  have hDt : D ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top hct
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hKr : 0 < (K : ℝ) := hK
  have hcontent : μ (f '' S) ≤ D * Measure.sphericalHausdorffContent k R S := by
    simp only [Measure.sphericalHausdorffContent, ENNReal.mul_iInf_of_ne hD₀ hDt]
    refine le_iInf fun I => le_iInf fun x => le_iInf fun r =>
      le_iInf fun hr => le_iInf fun hrR => le_iInf fun hcover => ?_
    have himage : f '' S ⊆ ⋃ i, ball (f (x i)) ((K : ℝ) * r i) := by
      rintro y ⟨z, hz, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
      have hzT : z ∈ T := hbuffer z hz (mem_ball_self hR)
      have hxi : x i ∈ ball z R := by
        rw [mem_ball, dist_comm]
        exact hi.trans_le (hrR i)
      have hxiT := hbuffer z hz hxi
      refine mem_iUnion.mpr ⟨i, ?_⟩
      exact (hf.dist_le_mul z hzT (x i) hxiT).trans_lt
        (mul_lt_mul_of_pos_left hi hKr)
    calc
      μ (f '' S) ≤ μ (⋃ i, ball (f (x i)) ((K : ℝ) * r i)) := measure_mono himage
      _ ≤ ∑' i, μ (ball (f (x i)) ((K : ℝ) * r i)) := measure_iUnion_le _
      _ ≤ ∑' i, c * ENNReal.ofReal ((K : ℝ) * r i) ^ k :=
        ENNReal.tsum_le_tsum fun i => hball _ _ (mul_pos hKr (hr i))
          (mul_le_mul_of_nonneg_left (hrR i) hKr.le)
      _ = ∑' i, D * ENNReal.ofReal (r i) ^ k := by
        simp only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          mul_pow, D, mul_assoc]
      _ = D * ∑' i, ENNReal.ofReal (r i) ^ k := ENNReal.tsum_mul_left
  apply hcontent.trans
  have hh : Measure.sphericalHausdorffContent k R S ≤
      (Measure.sphericalHausdorffMeasure k : Measure E) S := by
    rw [Measure.sphericalHausdorffMeasure_apply]
    exact le_iSup_of_le R (le_iSup_of_le hR le_rfl)
  exact mul_le_mul_right hh D

end LipschitzOnWith
end

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace LipschitzWith

variable {E : Type*} [MetricSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- A nonexpanding image has mass bounded by the source's actual spherical
covering measure when all sufficiently small target ball masses obey the displayed bound. -/
theorem measure_image_le_mul_sphericalHausdorffMeasure
    {f : E → Y} (hf : LipschitzWith 1 f) (μ : Measure Y) (k : ℕ)
    {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hct : c ≠ (⊤ : ℝ≥0∞))
    {R : ℝ} (hR : 0 < R)
    (hball : ∀ y : Y, ∀ r : ℝ, 0 < r → r ≤ R →
      μ (ball y r) ≤ c * ENNReal.ofReal r ^ k)
    (S : Set E) :
    μ (f '' S) ≤ c * (Measure.sphericalHausdorffMeasure k : Measure E) S := by
  have h := LipschitzOnWith.measure_image_le_mul_sphericalHausdorffMeasure_of_ball_subset
    (S := S) (hf.lipschitzOnWith (s := Set.univ))
    (by norm_num : (0 : ℝ≥0) < 1) μ k hc₀ hct hR
    (fun _ _ => subset_univ _) (by simpa only [NNReal.coe_one, one_mul] using hball)
  simpa only [ENNReal.coe_one, one_pow, mul_one] using h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Covering an actual positive-radius ball in a finite-dimensional target
forces a sharp lower bound on source spherical mass. The target may be trivial;
then the bound is one, with the natural zero-dimensional exponent. -/
theorem pow_le_sphericalHausdorffMeasure_of_ball_subset_image
    {f : E → F} (hf : LipschitzWith 1 f) {S : Set E} (y : F)
    {r : ℝ} (hr : 0 < r) (hcover : ball y r ⊆ f '' S) :
    ENNReal.ofReal r ^ Module.finrank ℝ F ≤
      (Measure.sphericalHausdorffMeasure (Module.finrank ℝ F) : Measure E) S := by
  let μ : Measure F := Measure.hausdorffMeasure (Module.finrank ℝ F : ℝ)
  have hc₀ : μ (ball (0 : F) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have hct : μ (ball (0 : F) 1) ≠ (⊤ : ℝ≥0∞) := measure_ball_lt_top.ne
  have hbound := hf.measure_image_le_mul_sphericalHausdorffMeasure μ
    (Module.finrank ℝ F) hc₀ hct (by norm_num : (0 : ℝ) < 1) (fun z t ht _htone => by
      rw [μ.addHaar_ball_of_pos z ht, ENNReal.ofReal_pow ht.le]
      exact le_of_eq (mul_comm _ _)) S
  have hm : μ (ball (0 : F) 1) * ENNReal.ofReal r ^ Module.finrank ℝ F ≤
      μ (ball (0 : F) 1) *
        (Measure.sphericalHausdorffMeasure (Module.finrank ℝ F) : Measure E) S := by
    calc
      _ = μ (ball y r) := by
        rw [μ.addHaar_ball_of_pos y hr, ENNReal.ofReal_pow hr.le, mul_comm]
      _ ≤ μ (f '' S) := measure_mono hcover
      _ ≤ _ := hbound
  exact (ENNReal.mul_le_mul_iff_right hc₀ hct).mp hm

end LipschitzWith
end
