/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.SphericalImage
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! # Sharp spherical images from a finite-dimensional parameter space

Centered Besicovitch covers and Haar scaling give the sharp image bound
into every metric target. The canonical content identity is reused.
Arbitrary subsets, zero dimension, zero constants and infinite mass are included.

Source: Chow--Jiang--Naber, Chapter2, l:spherical:sharp_parameter_image,
working revision V198.
-/

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section

private theorem spherical_zero_eq_raw
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (Measure.sphericalHausdorffMeasure 0 : Measure X) = Measure.hausdorffMeasure 0 := by
  apply le_antisymm
  · simpa only [Nat.cast_zero] using
      (Measure.sphericalHausdorffMeasure_le_hausdorffMeasure (X := X) 0)
  simpa only [Nat.cast_zero, pow_zero, one_smul] using
    Measure.hausdorffMeasure_le_two_pow_sphericalHausdorffMeasure (X := X) 0

private theorem spherical_subsingleton_eq_zero
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} (hk : 0 < k) {S : Set X} (hS : S.Subsingleton) :
    (Measure.sphericalHausdorffMeasure k : Measure X) S = 0 := by
  apply (Measure.sphericalHausdorffMeasure_null_iff k S).2
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp only [measure_empty]
  have hsub : S ⊆ {x} := fun y hy => hS hy hx
  let : NullSingletonClass (Measure.hausdorffMeasure (k : ℝ) : Measure X) :=
    Measure.nullSingletonClass_hausdorff X
    (show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk)
  exact le_antisymm ((measure_mono hsub).trans_eq (measure_singleton x)) zero_le

section HaarImage

variable {P F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  [MetricSpace F] [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace F] [BorelSpace F] in
/-- The finite-scale bridge: all-point closed covers retain their centers in
the Lipschitz domain. A strictly larger constant turns their images into open
balls. The factor on the right is exact, apart from the chosen cover error. -/
private theorem spherical_content_image_le_inflated
    (μ : Measure P) [Measure.IsAddHaarMeasure μ] {S : Set P} {f : P → F} {K : ℝ≥0}
    (hf : LipschitzOnWith K f S) {a δ : ℝ} (ha : (K : ℝ) < a) (hδ : 0 < δ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    Measure.sphericalHausdorffContent (Module.finrank ℝ P) δ (f '' S) ≤
      (ENNReal.ofReal a ^ Module.finrank ℝ P / μ (ball (0 : P) 1)) * (μ S + ε) := by
  classical
  have ha₀ : 0 < a := lt_of_le_of_lt K.coe_nonneg ha
  have hv₀ : μ (ball (0 : P) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have hvt : μ (ball (0 : P) 1) ≠ ∞ := measure_ball_lt_top.ne
  let admissible : P → Set ℝ := fun _ => Ioo 0 (δ / a)
  have hfine : ∀ x ∈ S, ∀ η > 0, (admissible x ∩ Ioo 0 η).Nonempty := by
    intro x _hx η hη
    have hm : 0 < min (δ / a) η := lt_min (div_pos hδ ha₀) hη
    refine ⟨min (δ / a) η / 2, ?_⟩
    have hr : 0 < min (δ / a) η / 2 := by positivity
    have hlt : min (δ / a) η / 2 < min (δ / a) η := by linarith
    exact ⟨⟨hr, hlt.trans_le (min_le_left _ _)⟩,
      ⟨hr, hlt.trans_le (min_le_right _ _)⟩⟩
  obtain ⟨t, r, ht, htS, hrad, hcover, hsum⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le μ hε admissible S hfine
  let : Countable t := ht.to_subtype
  have hr (i : t) : 0 < r i := (hrad i i.property).1
  have hrδ (i : t) : a * r i ≤ δ := by
    have hh := (hrad i i.property).2
    have hmul : r i * a < δ := (lt_div_iff₀ ha₀).mp hh
    simpa only [mul_comm] using hmul.le
  have himage : f '' S ⊆ ⋃ i : t, ball (f i) (a * r i) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hcover hz)
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    exact (hf.dist_le_mul z hz x (htS hx)).trans_lt
      ((mul_le_mul_of_nonneg_left hzx K.coe_nonneg).trans_lt
        (mul_lt_mul_of_pos_right ha (hr ⟨x, hx⟩)))
  have heach (i : t) : ENNReal.ofReal (a * r i) ^ Module.finrank ℝ P =
      (ENNReal.ofReal a ^ Module.finrank ℝ P / μ (ball (0 : P) 1)) *
        μ (closedBall (i : P) (r i)) := by
    rw [μ.addHaar_closedBall (i : P) (hr i).le,
      ENNReal.ofReal_pow (hr i).le, ENNReal.ofReal_mul ha₀.le, mul_pow]
    symm
    calc
      (ENNReal.ofReal a ^ Module.finrank ℝ P / μ (ball (0 : P) 1)) *
          (ENNReal.ofReal (r i) ^ Module.finrank ℝ P * μ (ball (0 : P) 1)) =
          (ENNReal.ofReal a ^ Module.finrank ℝ P *
            ENNReal.ofReal (r i) ^ Module.finrank ℝ P) *
              ((μ (ball (0 : P) 1))⁻¹ * μ (ball (0 : P) 1)) := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hv₀ hvt, mul_one]
  calc
    Measure.sphericalHausdorffContent (Module.finrank ℝ P) δ (f '' S) ≤
        ∑' i : t, ENNReal.ofReal (a * r i) ^ Module.finrank ℝ P :=
      Measure.sphericalHausdorffContent_le_tsum_of_ball_cover _ δ _ (fun i : t => f i)
        (fun i => a * r i) (fun i => mul_pos ha₀ (hr i)) hrδ himage
    _ = (ENNReal.ofReal a ^ Module.finrank ℝ P / μ (ball (0 : P) 1)) *
        ∑' i : t, μ (closedBall (i : P) (r i)) := by
      simp_rw [heach]
      exact ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right hsum _

private theorem spherical_image_le_inflated
    (μ : Measure P) [Measure.IsAddHaarMeasure μ] {S : Set P} {f : P → F} {K : ℝ≥0}
    (hf : LipschitzOnWith K f S) {a : ℝ} (ha : (K : ℝ) < a) :
    Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) (f '' S) ≤
      (ENNReal.ofReal a ^ Module.finrank ℝ P / μ (ball (0 : P) 1)) * μ S := by
  have hv₀ : μ (ball (0 : P) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have hc : ENNReal.ofReal a ^ Module.finrank ℝ P / μ (ball (0 : P) 1) ≠ ∞ := by
    simp [ENNReal.div_eq_top, hv₀]
  apply (le_of_eq (Measure.sphericalHausdorffMeasure_apply _ _)).trans
  refine iSup_le fun δ => iSup_le fun hδ => ?_
  have hcont : Continuous (fun ε : ℝ =>
      (ENNReal.ofReal a ^ Module.finrank ℝ P / μ (ball (0 : P) 1)) *
        (μ S + ENNReal.ofReal ε)) :=
    (ENNReal.continuous_const_mul hc).comp
      (continuous_const.add ENNReal.continuous_ofReal)
  have hlim := (hcont.tendsto 0).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply ge_of_tendsto (by simpa only [ENNReal.ofReal_zero, add_zero] using hlim)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact spherical_content_image_le_inflated μ hf ha hδ
    (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε).ne'

end HaarImage

namespace LipschitzOnWith

variable {P F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  [MetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- A Lipschitz map defined on an arbitrary subset of a finite-dimensional
real normed space into a metric space has sharply bounded spherical image mass.
The normalization
uses any actual Haar measure; no finiteness of the subset or image is assumed. -/
theorem sphericalHausdorffMeasure_image_le_div_addHaar_ball
    {S : Set P} {f : P → F} {K : ℝ≥0} (hf : LipschitzOnWith K f S)
    (μ : Measure P) [Measure.IsAddHaarMeasure μ] :
    Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) (f '' S) ≤
      (K : ℝ≥0∞) ^ Module.finrank ℝ P * (μ S / μ (ball (0 : P) 1)) := by
  have hv₀ : μ (ball (0 : P) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have hvt : μ (ball (0 : P) 1) ≠ ∞ := measure_ball_lt_top.ne
  by_cases hk : Module.finrank ℝ P = 0
  · let : Subsingleton P := Module.finrank_zero_iff.mp hk
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [image_empty, measure_empty]
      exact zero_le
    have hS : S = {x} := by
      apply Subset.antisymm
      · intro z _hz
        exact Subsingleton.elim z x
      · exact singleton_subset_iff.mpr hx
    have hb : ball (0 : P) 1 = {x} := by
      ext z
      constructor
      · intro _hz
        exact Subsingleton.elim z x
      · intro _hz
        change dist z 0 < 1
        rw [dist_eq_zero.mpr (Subsingleton.elim z 0)]
        exact zero_lt_one
    rw [hS, image_singleton, hk, spherical_zero_eq_raw,
      Measure.hausdorffMeasure_zero_singleton, pow_zero, one_mul, ← hb,
      ENNReal.div_self hv₀ hvt]
  have hkpos : 0 < Module.finrank ℝ P := Nat.pos_of_ne_zero hk
  by_cases hK : K = 0
  · have hs : (f '' S).Subsingleton := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      apply dist_eq_zero.mp
      apply le_antisymm _ dist_nonneg
      simpa only [hK, NNReal.coe_zero, zero_mul] using hf.dist_le_mul x hx y hy
    rw [spherical_subsingleton_eq_zero hkpos hs]
    exact zero_le
  by_cases hS : μ S = ∞
  · simp only [hS, ENNReal.top_div_of_ne_top hvt]
    rw [ENNReal.mul_top]
    · exact le_top
    · exact pow_ne_zero _ (by exact_mod_cast hK)
  have hcont : Continuous (fun a : ℝ =>
      (ENNReal.ofReal a ^ Module.finrank ℝ P / μ (ball (0 : P) 1)) * μ S) :=
    (ENNReal.continuous_mul_const hS).comp
      ((ENNReal.continuous_div_const _ hv₀).comp
        ((ENNReal.continuous_pow _).comp ENNReal.continuous_ofReal))
  have hlim := (hcont.tendsto (K : ℝ)).mono_left
    (show 𝓝[>] (K : ℝ) ≤ 𝓝 (K : ℝ) from nhdsWithin_le_nhds)
  apply ge_of_tendsto (by
    simpa only [ENNReal.ofReal_coe_nnreal, div_eq_mul_inv, mul_assoc, mul_left_comm,
      mul_comm] using hlim)
  filter_upwards [self_mem_nhdsWithin] with a ha
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    spherical_image_le_inflated μ hf ha

end LipschitzOnWith

namespace MeasureTheory.Measure

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

/-- On a finite-dimensional real normed space, actual spherical covering
measure is Haar measure normalized to give the open unit ball mass one.
The formula holds for arbitrary, possibly nonmeasurable sets. -/
theorem sphericalHausdorffMeasure_eq_div_addHaar_ball
    (μ : Measure P) [Measure.IsAddHaarMeasure μ] (S : Set P) :
    sphericalHausdorffMeasure (Module.finrank ℝ P) S = μ S / μ (ball (0 : P) 1) := by
  have hv₀ : μ (ball (0 : P) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have hvt : μ (ball (0 : P) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hid : LipschitzOnWith 1 (id : P → P) S := LipschitzWith.id.lipschitzOnWith
  have hupper := hid.sphericalHausdorffMeasure_image_le_div_addHaar_ball μ
  simp only [image_id, ENNReal.coe_one, one_pow, one_mul] at hupper
  apply le_antisymm hupper
  rcases subsingleton_or_nontrivial P with hP | hP
  · let : Subsingleton P := hP
    have hk : Module.finrank ℝ P = 0 := Module.finrank_zero_iff.mpr hP
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [measure_empty, ENNReal.zero_div, le_refl]
    have hS : S = {x} := by
      apply Subset.antisymm
      · intro z _hz
        exact Subsingleton.elim z x
      · exact singleton_subset_iff.mpr hx
    have hb : ball (0 : P) 1 = {x} := by
      ext z
      constructor
      · intro _hz
        exact Subsingleton.elim z x
      · intro _hz
        change dist z 0 < 1
        rw [dist_eq_zero.mpr (Subsingleton.elim z 0)]
        exact zero_lt_one
    rw [hS, hk, spherical_zero_eq_raw, hausdorffMeasure_zero_singleton,
      ← hb, ENNReal.div_self hv₀ hvt]
  let : Nontrivial P := hP
  apply (ENNReal.div_le_iff' hv₀ hvt).2
  have h := LipschitzWith.id.measure_image_le_mul_sphericalHausdorffMeasure μ
    (Module.finrank ℝ P) hv₀ hvt (by norm_num : (0 : ℝ) < 1) (fun x r hr _ => by
      rw [μ.addHaar_ball_of_pos x hr, ENNReal.ofReal_pow hr.le, mul_comm]) S
  simpa only [image_id] using h

/-- The unweighted spherical mass of every positive-radius ball in its
own finite-dimensional normed space is exactly the radius to the dimension. -/
theorem sphericalHausdorffMeasure_ball (x : P) {r : ℝ} (hr : 0 < r) :
    sphericalHausdorffMeasure (Module.finrank ℝ P) (ball x r) =
      ENNReal.ofReal r ^ Module.finrank ℝ P := by
  let μ : Measure P := hausdorffMeasure (Module.finrank ℝ P : ℝ)
  have hv₀ : μ (ball (0 : P) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have hvt : μ (ball (0 : P) 1) ≠ ∞ := measure_ball_lt_top.ne
  rw [sphericalHausdorffMeasure_eq_div_addHaar_ball μ,
    μ.addHaar_ball_of_pos x hr, ENNReal.ofReal_pow hr.le,
    ENNReal.mul_div_cancel_right hv₀ hvt]

end MeasureTheory.Measure

namespace LipschitzOnWith

variable {P F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  [MetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- Sharp spherical image inequality for a map into a metric space, Lipschitz
only on an arbitrary subset of a finite-dimensional real normed source. -/
theorem sphericalHausdorffMeasure_image_le
    {S : Set P} {f : P → F} {K : ℝ≥0} (hf : LipschitzOnWith K f S) :
    Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) (f '' S) ≤
      (K : ℝ≥0∞) ^ Module.finrank ℝ P *
        Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) S := by
  let μ : Measure P := Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ)
  rw [Measure.sphericalHausdorffMeasure_eq_div_addHaar_ball μ]
  exact hf.sphericalHausdorffMeasure_image_le_div_addHaar_ball μ

end LipschitzOnWith
end
