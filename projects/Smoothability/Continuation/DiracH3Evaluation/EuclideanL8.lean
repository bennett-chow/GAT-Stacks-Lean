import Continuation.DiracH3Evaluation.EuclideanL4
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! A fixed-support, four-dimensional vector W²,² to L8 estimate.
The support set may be empty or have zero volume. Constants precede the function.
Ordered second derivatives are inner index i, then outer index j. -/
noncomputable section
namespace IndexTheory.Index.EuclideanSobolevEight
open MeasureTheory
open scoped ContDiff ENNReal NNReal
private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private local instance : Fact ((1 : ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "dirs" => (fun i : Fin n => EuclideanSpace.single i (1 : ℝ))

/-- A single fixed-support constant bounds the genuine L8 norm by all ordered
second-coordinate L2 norms, producing every required Lp membership. -/
theorem exists_uniform_L8_le_ordered_second_L2 (hn : n = 4)
    (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → F), ContDiff ℝ ∞ u → tsupport u ⊆ K →
      ∃ hu8 : MemLp u 8 volume,
      ∃ hdd2 : ∀ i j : Fin n, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ u y (dirs i)) x (dirs j)) 2 volume,
        ‖hu8.toLp u‖ ≤ C * ∑ i : Fin n, ∑ j : Fin n, ‖(hdd2 i j).toLp _‖ := by
  classical
  obtain ⟨C4, hC4, hFour⟩ :=
    EuclideanSobolevFour.exists_uniform_L4_le_coordinate_L2 (F := F) hn
  let C8 : ℝ≥0 := SNormLESNormFDerivOfEqConst F (volume : Measure E) (8 / 3)
  let m : ℝ := ((volume K : ℝ≥0∞) ^ (1 / 8 : ℝ)).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  refine ⟨(C8 : ℝ) * C4 * m, mul_nonneg (mul_nonneg C8.coe_nonneg hC4) hm, ?_⟩
  intro u hu huK
  have hc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport u) huK
  have hu8 : MemLp u 8 volume := hu.continuous.memLp_of_hasCompactSupport hc
  have hdi (i : Fin n) : ContDiff ℝ ∞ (fun x => fderiv ℝ u x (dirs i)) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  choose hdi4 hdd2 hdiBound using fun i : Fin n =>
    hFour (fun x => fderiv ℝ u x (dirs i)) (hdi i) (hc.fderiv_apply ℝ (dirs i))
  have hd4 : MemLp (fderiv ℝ u) 4 volume :=
    (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hdq : MemLp (fderiv ℝ u) ((8 : ℝ≥0∞) / 3) volume :=
    (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hcoord : eLpNorm (fderiv ℝ u) 4 volume ≤
      ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ u x (dirs i)) 4 volume := by
    calc
      _ ≤ eLpNorm (fun x => ∑ i : Fin n, ‖fderiv ℝ u x (dirs i)‖) 4 volume :=
        eLpNorm_mono_real hd4.aestronglyMeasurable fun x =>
          EuclideanSobolevFour.norm_le_sum_coordinate (fderiv ℝ u x)
      _ ≤ ∑ i : Fin n, eLpNorm (fun x => ‖fderiv ℝ u x (dirs i)‖) 4 volume := by
        simpa only [Finset.sum_fn] using
          (eLpNorm_sum_le (μ := (volume : Measure E)) (p := 4)
            (f := fun i : Fin n => fun x => ‖fderiv ℝ u x (dirs i)‖)
            (s := Finset.univ) (by norm_num))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact eLpNorm_norm _ (hdi4 i).aestronglyMeasurable
  have hcoordReal : ‖hd4.toLp (fderiv ℝ u)‖ ≤
      ∑ i : Fin n, ‖(hdi4 i).toLp _‖ := by
    have h := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun i _ => (hdi4 i).ne) hcoord
    simpa [Lp.norm_toLp, ENNReal.toReal_sum fun i _ => (hdi4 i).ne] using h
  have hdBound : ‖hd4.toLp (fderiv ℝ u)‖ ≤
      C4 * ∑ i : Fin n, ∑ j : Fin n, ‖(hdd2 i j).toLp _‖ := by
    exact hcoordReal.trans ((Finset.sum_le_sum fun i _ => hdiBound i).trans_eq
      (Finset.mul_sum Finset.univ _ _).symm)
  have hdSupport : Function.support (fderiv ℝ u) ⊆ K :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans huK)
  have hCompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := (volume : Measure E).restrict K) (f := fderiv ℝ u)
    (p := (8 : ℝ≥0∞) / 3) (q := 4) (by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      norm_num)
      hd4.aestronglyMeasurable.restrict
  rw [eLpNorm_restrict_eq_of_support_subset hd4.aestronglyMeasurable hdSupport,
    eLpNorm_restrict_eq_of_support_subset hd4.aestronglyMeasurable hdSupport] at hCompare
  norm_num only [Measure.restrict_apply_univ, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    one_div, inv_div, div_sub_div_same, sub_self, div_self, sub_eq_add_neg] at hCompare
  have hCompare' : eLpNorm (fderiv ℝ u) ((8 : ℝ≥0∞) / 3) volume ≤
      eLpNorm (fderiv ℝ u) 4 volume * (volume K) ^ (1 / 8 : ℝ) := by
    exact hCompare
  have hvol : (volume K : ℝ≥0∞) ^ (1 / 8 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have hCompareReal : (eLpNorm (fderiv ℝ u) ((8 : ℝ≥0∞) / 3) volume).toReal ≤
      ‖hd4.toLp (fderiv ℝ u)‖ * m := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hd4.ne hvol) hCompare'
    simpa [Lp.norm_toLp, ENNReal.toReal_mul, m] using h
  have hdim : Module.finrank ℝ E = 4 := by simpa using hn
  have hGNS := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E)
    (hu.of_le (by simp) : ContDiff ℝ 1 u) hc
    (p := (8 / 3 : ℝ≥0)) (p' := (8 : ℝ≥0))
    (by exact_mod_cast (show (1 : ℝ) ≤ 8 / 3 by norm_num))
    (by rw [hdim]; norm_num) (by rw [hdim]; norm_num)
  have hGNS' : eLpNorm u 8 volume ≤ (C8 : ℝ≥0∞) *
      eLpNorm (fderiv ℝ u) ((8 : ℝ≥0∞) / 3) volume := by
    simpa [C8] using hGNS
  have hGNSReal : ‖hu8.toLp u‖ ≤ (C8 : ℝ) *
      (eLpNorm (fderiv ℝ u) ((8 : ℝ≥0∞) / 3) volume).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (show (C8 : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top) hdq.ne) hGNS'
    simpa [Lp.norm_toLp, ENNReal.toReal_mul, C8] using h
  refine ⟨hu8, hdd2, ?_⟩
  calc
    _ ≤ (C8 : ℝ) * (‖hd4.toLp (fderiv ℝ u)‖ * m) :=
      hGNSReal.trans (mul_le_mul_of_nonneg_left hCompareReal C8.coe_nonneg)
    _ ≤ (C8 : ℝ) * ((C4 * ∑ i, ∑ j, ‖(hdd2 i j).toLp _‖) * m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdBound hm) C8.coe_nonneg
    _ = _ := by ring

end IndexTheory.Index.EuclideanSobolevEight
