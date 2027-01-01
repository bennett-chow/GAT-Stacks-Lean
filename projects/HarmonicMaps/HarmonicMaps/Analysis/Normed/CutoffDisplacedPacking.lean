/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Normed.UniformPacking
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Finset.Max

/-!
# Packing for centers displaced from a carrier

A 2-Lipschitz cutoff compares radii of witness balls
meeting one point. Near-cutoff witnesses are disjoint; the remaining witnesses
have bounded multiplicity by actual ambient packing. Lower mass on these
carrier-centered witness balls then controls the original radii.

No upper bound for the desired packing, countability of the
index type, or measurability of the carrier/collar is assumed. The collar and
every lower-mass scale are explicit. For the terminal application beta=200,
L=400 in the high-band class, and L=50/rho_low in the low-band class.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section

private theorem displaced_bad_overlap_card_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {I : Type*}
    (T : Finset I) (y x : I → E) (s : I → ℝ) (c : E → ℝ)
    (hc : LipschitzWith 2 c) {L : ℝ} (hL : 10 ≤ L)
    (hs : ∀ i, 0 < s i)
    (hbound : ∀ i, c (x i) ≤ L * s i)
    (hoff : ∀ i, dist (y i) (x i) ≤ c (x i) / 100)
    (hdisj : Pairwise (fun i j =>
      Disjoint (ball (y i) (s i / 5)) (ball (y j) (s j / 5))))
    (hbad : ∀ i ∈ T, 10 * s i < c (x i))
    (z : E) (hcommon : ∀ i ∈ T, z ∈ ball (x i) (s i / 100)) :
    (T.card : ℝ) ≤ (1 + 10 * (L + 1) ^ 2) ^ finrank ℝ E := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨m, hm, hmax⟩ := T.exists_max_image s hT
    have hL1 : 0 < L + 1 := by linarith only [hL]
    have hsm := hs m
    have hratio (i : I) (hi : i ∈ T) : s m < (L + 1) * s i := by
      have hmi : dist (x m) (x i) < (s m + s i) / 100 := by
        have hmz : dist (x m) z < s m / 100 := by
          simpa only [mem_ball, dist_comm] using hcommon m hm
        have hiz : dist z (x i) < s i / 100 := hcommon i hi
        exact (dist_triangle (x m) z (x i)).trans_lt (by linarith only [hmz, hiz])
      have hcd : |c (x m) - c (x i)| ≤ 2 * dist (x m) (x i) := by
        simpa only [Real.dist_eq, NNReal.coe_ofNat] using hc.dist_le_mul (x m) (x i)
      have hcm : c (x m) - c (x i) ≤ 2 * dist (x m) (x i) :=
        (le_abs_self _).trans hcd
      have hsi := hs i
      have hbm := hbad m hm
      have hbi := hbound i
      nlinarith only [hmi, hcm, hsm, hsi, hbm, hbi, hL]
    let ε := s m / (5 * (L + 1))
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hεs (i : I) (hi : i ∈ T) : ε ≤ s i / 5 := by
      dsimp only [ε]
      apply (div_le_iff₀ (by positivity : 0 < 5 * (L + 1))).mpr
      have hh := (hratio i hi).le
      nlinarith only [hh]
    have hsep (i : I) (hi : i ∈ T) (j : I) (_hj : j ∈ T) (hij : i ≠ j) :
        ε ≤ dist (y i) (y j) := by
      have hnot : y j ∉ ball (y i) (s i / 5) := by
        intro hmem
        exact Set.disjoint_left.mp (hdisj hij) hmem
          (mem_ball_self (by have hh := hs j; positivity))
      have hd : s i / 5 ≤ dist (y j) (y i) := le_of_not_gt hnot
      simpa only [dist_comm] using (hεs i hi).trans hd
    have hinj : Set.InjOn y (T : Set I) := by
      intro i hi j hj hij
      by_contra hne
      have hh := hsep i hi j hj hne
      rw [hij, dist_self] at hh
      exact (not_le_of_gt hε) hh
    have hball (i : I) (hi : i ∈ T) : dist (y i) z ≤ (L + 1) * s m := by
      have hzi : dist (x i) z < s i / 100 := by
        simpa only [mem_ball, dist_comm] using hcommon i hi
      have htri := dist_triangle (y i) (x i) z
      have hofi := hoff i
      have hbi := hbound i
      have hsi := hs i
      have hnonneg := mul_nonneg hL1.le hsi.le
      have hfirst : dist (y i) z ≤ (L + 1) * s i := by
        nlinarith only [hzi, htri, hofi, hbi, hnonneg]
      exact hfirst.trans (mul_le_mul_of_nonneg_left (hmax i hi) hL1.le)
    have hcard := (T.image y).card_le_pow_of_separated_closedBall z
      (by positivity : 0 ≤ (L + 1) * s m) hε
      (by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact hball i hi)
      (by
        intro a ha b hb hab
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact hsep i hi j hj (fun h => hab (congrArg y h)))
    have heq : 1 + 2 * ((L + 1) * s m) / ε = 1 + 10 * (L + 1) ^ 2 := by
      dsimp only [ε]
      field_simp [(hs m).ne', hL1.ne']
      ring
    simpa only [Finset.card_image_of_injOn hinj, heq] using hcard
  · have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

private theorem displaced_overlap_card_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {I : Type*}
    (T : Finset I) (y x : I → E) (s : I → ℝ) (c : E → ℝ)
    (hc : LipschitzWith 2 c) {L : ℝ} (hL : 10 ≤ L)
    (hs : ∀ i, 0 < s i) (hbound : ∀ i, c (x i) ≤ L * s i)
    (hoff : ∀ i, dist (y i) (x i) ≤ c (x i) / 100)
    (hdisj : Pairwise (fun i j =>
      Disjoint (ball (y i) (s i / 5)) (ball (y j) (s j / 5))))
    (z : E) (hcommon : ∀ i ∈ T, z ∈ ball (x i) (s i / 100)) :
    (T.card : ℝ) ≤ 1 + (1 + 10 * (L + 1) ^ 2) ^ finrank ℝ E := by
  classical
  let G := T.filter (fun i => c (x i) ≤ 10 * s i)
  let B := T.filter (fun i => ¬ c (x i) ≤ 10 * s i)
  have hG : G.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    have hinside (l : I) (hl : l ∈ G) : z ∈ ball (y l) (s l / 5) := by
      obtain ⟨hlT, hlc⟩ := Finset.mem_filter.mp hl
      have hzl : dist z (x l) < s l / 100 := hcommon l hlT
      have hxl : dist (x l) (y l) ≤ c (x l) / 100 := by
        simpa only [dist_comm] using hoff l
      have hsl := hs l
      exact (dist_triangle z (x l) (y l)).trans_lt
        (by linarith only [hzl, hxl, hlc, hsl])
    exact Set.disjoint_left.mp (hdisj hij) (hinside i hi) (hinside j hj)
  have hB : (B.card : ℝ) ≤ (1 + 10 * (L + 1) ^ 2) ^ finrank ℝ E :=
    displaced_bad_overlap_card_le B y x s c hc hL hs hbound hoff hdisj
      (fun i hi => lt_of_not_ge (Finset.mem_filter.mp hi).2) z
      (fun i hi => hcommon i (Finset.mem_filter.mp hi).1)
  have hsplit : G.card + B.card = T.card := T.card_filter_add_card_filter_not _
  have hGR : (G.card : ℝ) ≤ 1 := by exact_mod_cast hG
  have hsplitR : (G.card : ℝ) + (B.card : ℝ) = T.card := by exact_mod_cast hsplit
  linarith only [hGR, hB, hsplitR]

private theorem sum_measure_le_of_displaced_balls
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {I : Type*} (T : Finset I) (μ : Measure E)
    (y x : I → E) (s : I → ℝ) (c : E → ℝ) (hc : LipschitzWith 2 c)
    {L : ℝ} (hL : 10 ≤ L) (hs : ∀ i, 0 < s i)
    (hbound : ∀ i, c (x i) ≤ L * s i)
    (hoff : ∀ i, dist (y i) (x i) ≤ c (x i) / 100)
    (hdisj : Pairwise (fun i j =>
      Disjoint (ball (y i) (s i / 5)) (ball (y j) (s j / 5)))) :
    ∑ i ∈ T, μ (ball (x i) (s i / 100)) ≤
      ENNReal.ofReal (1 + (1 + 10 * (L + 1) ^ 2) ^ finrank ℝ E) * μ univ := by
  classical
  let f : I → E → ℝ≥0∞ := fun i => (ball (x i) (s i / 100)).indicator (fun _ => 1)
  have hf (i : I) : Measurable (f i) := measurable_const.indicator measurableSet_ball
  have hpoint (z : E) : ∑ i ∈ T, f i z ≤
      ENNReal.ofReal (1 + (1 + 10 * (L + 1) ^ 2) ^ finrank ℝ E) := by
    have hh := displaced_overlap_card_le
      (T.filter (fun i => z ∈ ball (x i) (s i / 100)))
      y x s c hc hL hs hbound hoff hdisj z
      (fun i hi => (Finset.mem_filter.mp hi).2)
    have heq : ∑ i ∈ T, f i z =
        ((T.filter (fun i => z ∈ ball (x i) (s i / 100))).card : ℝ≥0∞) := by
      simp only [f, Set.indicator_apply, Finset.sum_boole]
    rw [heq]
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hh
  calc
    ∑ i ∈ T, μ (ball (x i) (s i / 100)) = ∑ i ∈ T, ∫⁻ z, f i z ∂μ := by
      apply Finset.sum_congr rfl
      intro i _hi
      simp only [f, lintegral_indicator_const measurableSet_ball, one_mul]
    _ = ∫⁻ z, ∑ i ∈ T, f i z ∂μ := (lintegral_finsetSum T (fun i _ => hf i)).symm
    _ ≤ ∫⁻ _z, ENNReal.ofReal
        (1 + (1 + 10 * (L + 1) ^ 2) ^ finrank ℝ E) ∂μ := lintegral_mono hpoint
    _ = _ := lintegral_const _

namespace Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Disjoint balls centered near cutoff-controlled carrier points have bounded
content. The only mass inputs are an actual collar upper bound and a lower bound
on carrier-centered balls at the stated scales. Witness-ball containment keeps
both estimates on the same measure and collar. The index type and carrier need
not be countable or measurable, and the exponent may be zero. -/
theorem tsum_pow_le_of_cutoff_displaced_centers
    (μ : Measure E) (K V : Set E) (k : ℕ) {β r₀ L : ℝ}
    (hβ : 0 < β) (hL : 10 ≤ L) (B : ℝ≥0∞) (hupper : μ (K ∩ V) ≤ B)
    (hlower : ∀ z ∈ K ∩ V, ∀ t : ℝ, 0 < t → t ≤ r₀ → ball z t ⊆ V →
      ENNReal.ofReal (t / β) ^ k ≤ μ (K ∩ ball z t))
    (c : E → ℝ) (hc : LipschitzWith 2 c)
    {I : Type*} (y x : I → E) (s : I → ℝ)
    (hs : ∀ i, 0 < s i) (hx : ∀ i, x i ∈ K)
    (hscale : ∀ i, s i / 100 ≤ r₀)
    (hwindow : ∀ i, ball (x i) (s i / 100) ⊆ V)
    (hbound : ∀ i, c (x i) ≤ L * s i)
    (hoff : ∀ i, dist (y i) (x i) ≤ c (x i) / 100)
    (hdisj : Pairwise (fun i j =>
      Disjoint (ball (y i) (s i / 5)) (ball (y j) (s j / 5)))) :
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      ENNReal.ofReal (100 * β) ^ k *
        ENNReal.ofReal (1 + (1 + 10 * (L + 1) ^ 2) ^ finrank ℝ E) * B := by
  classical
  let ν := μ.restrict (K ∩ V)
  have hlow (i : I) : ENNReal.ofReal ((s i / 100) / β) ^ k ≤
      ν (ball (x i) (s i / 100)) := by
    have hsi : 0 < s i / 100 := by have hh := hs i; positivity
    have hxi : x i ∈ K ∩ V := ⟨hx i, hwindow i (mem_ball_self hsi)⟩
    have hh := hlower (x i) hxi (s i / 100) hsi (hscale i) (hwindow i)
    have heq : ball (x i) (s i / 100) ∩ (K ∩ V) = K ∩ ball (x i) (s i / 100) := by
      ext z
      exact ⟨fun hz => ⟨hz.2.1, hz.1⟩,
        fun hz => ⟨hz.2, hz.1, hwindow i hz.2⟩⟩
    simpa only [ν, Measure.restrict_apply measurableSet_ball, heq] using hh
  have hpoint (i : I) : ENNReal.ofReal (s i) ^ k ≤
      ENNReal.ofReal (100 * β) ^ k * ν (ball (x i) (s i / 100)) := by
    have hscale' : ENNReal.ofReal (s i) =
        ENNReal.ofReal (100 * β) * ENNReal.ofReal ((s i / 100) / β) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 100 * β), div_div]
      congr 1
      exact (mul_div_cancel₀ (s i) (by positivity : 100 * β ≠ 0)).symm
    calc
      ENNReal.ofReal (s i) ^ k =
          ENNReal.ofReal (100 * β) ^ k * ENNReal.ofReal ((s i / 100) / β) ^ k := by
        rw [hscale', mul_pow]
      _ ≤ _ := mul_le_mul' le_rfl (hlow i)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro T
  calc
    ∑ i ∈ T, ENNReal.ofReal (s i) ^ k ≤
        ∑ i ∈ T, ENNReal.ofReal (100 * β) ^ k *
          ν (ball (x i) (s i / 100)) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = ENNReal.ofReal (100 * β) ^ k *
        ∑ i ∈ T, ν (ball (x i) (s i / 100)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (100 * β) ^ k *
        (ENNReal.ofReal (1 + (1 + 10 * (L + 1) ^ 2) ^ finrank ℝ E) * ν univ) :=
      mul_le_mul' le_rfl
        (sum_measure_le_of_displaced_balls T ν y x s c hc hL hs hbound hoff hdisj)
    _ ≤ _ := by
      rw [Measure.restrict_apply_univ]
      simpa only [mul_assoc] using mul_le_mul'
        (le_refl (ENNReal.ofReal (100 * β) ^ k *
          ENNReal.ofReal (1 + (1 + 10 * (L + 1) ^ 2) ^ finrank ℝ E))) hupper

end Metric
end
