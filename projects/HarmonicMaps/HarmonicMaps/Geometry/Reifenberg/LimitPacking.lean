/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitLowerMass
import HarmonicMaps.MeasureTheory.LocalMass

import Mathlib.Analysis.Normed.Module.Basic

import HarmonicMaps.Analysis.Normed.CutoffDisplacedPacking

import Mathlib.MeasureTheory.Measure.Map
import HarmonicMaps.Analysis.Normed.FiniteParentPacking
/-!
# Arbitrary-index packing near the actual limit carrier

The actual all-positive-radius lower mass and a collar upper-mass bound give
packing for disjoint balls whose half-balls meet the inner carrier. The total
collar mass follows from the existing quantitative internal-net theorem. No
finite-mass, carrier-measurability, or countability premise is added.

This concerns the SAME actual limit range and supplied finite parent markers.
The marker bounds retain their actual-D parent geometry. Original-source
construction and full annular identification remain separate applications.
Source: Chow--Jiang--Naber, Chapter6, `c:reifenberg:all_positive_lower_mass`,
and Chapter9, revision2026-10-26-v98, `c:annular_decomp:gram_actual_carrier_packing`.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Collar upper mass and the actual stopping budget bound an arbitrary-index
packing meeting the inner actual image. The index type need not be countable,
and the test centers need not lie in the image. The exponent includes k=0. -/
theorem tsum_pow_le_of_disjoint_balls_half_meet_limitMap_in_ball
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (bWindow : ℝ) (hb0 : 0 ≤ bWindow) (hb1 : bWindow ≤ 1)
    (hupper : ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : E) (bWindow + 1 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)
    {I : Type*} (p : I → E) (s : I → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (ball (p i) (s i)) (ball (p j) (s j))))
    (hmeet : ∀ i, (ball (p i) (s i / 2) ∩
      (range (D.limitMap hF) ∩ ball (0 : E) bWindow)).Nonempty)
    (hcap : ∀ i, s i ≤ 1) :
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      (12800 : ℝ≥0∞) ^ k *
        ENNReal.ofReal ((1 + 4 * (bWindow + 1 / 64) / r₀) ^ finrank ℝ E) *
          (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k := by
  classical
  let K := range (D.limitMap hF)
  let T := K ∩ ball (0 : E) (bWindow + 1 / 64)
  let ν : Measure E := Measure.sphericalHausdorffMeasure k
  let μ : Measure E := ν.restrict T
  have hball : ∀ z ∈ K ∩ ball (0 : E) (bWindow + 1 / 64),
      μ (ball z r₀) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k := by
    intro z hz
    change ν.restrict T (ball z r₀) ≤ _
    rw [Measure.restrict_apply measurableSet_ball]
    have hsub : ball z r₀ ∩ T ⊆ K ∩ ball z r₀ := fun _ hy => ⟨hy.2.1, hy.1⟩
    exact (measure_mono hsub).trans
      (hupper z hz r₀ hr₀ le_rfl)
  have htotal : ν T ≤
      ENNReal.ofReal ((1 + 4 * (bWindow + 1 / 64) / r₀) ^ finrank ℝ E) *
        ((U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k) := by
    have hh := MeasureTheory.measure_inter_ball_le_of_internal_ball_bound
      μ K (0 : E) (by positivity : 0 ≤ bWindow + 1 / 64) hr₀
      ((U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k) hball
    change μ T ≤ _ at hh
    simpa only [μ, Measure.restrict_apply_self] using hh
  choose z hz using hmeet
  have hs (i : I) : 0 < s i := by
    have hi : dist (z i) (p i) < s i / 2 := (hz i).1
    linarith only [hi, dist_nonneg (x := z i) (y := p i)]
  have hpoint (i : I) : ENNReal.ofReal (s i) ^ k ≤
      (12800 : ℝ≥0∞) ^ k * μ (ball (p i) (s i)) := by
    have hsi : 0 < s i := hs i
    have hzi : z i ∈ ball (0 : E) 1 :=
      ball_subset_ball hb1 (hz i).2.2
    have hsmall : ball (z i) (s i / 64) ⊆ ball (p i) (s i) := by
      intro y hy
      have hy' : dist y (z i) < s i / 64 := hy
      have hzi' : dist (z i) (p i) < s i / 2 := (hz i).1
      exact (dist_triangle y (z i) (p i)).trans_lt (by linarith only [hy', hzi', hs i])
    have hcollar : ball (z i) (s i / 64) ⊆ ball (0 : E) (bWindow + 1 / 64) := by
      intro y hy
      have hy' : dist y (z i) < s i / 64 := hy
      have hzi' : dist (z i) 0 < bWindow := (hz i).2.2
      exact (dist_triangle y (z i) 0).trans_lt
        (by linarith only [hy', hzi', hcap i])
    have hlow := D.pow_le_sphericalHausdorffMeasure_limitMap_inter_ball_of_stopping_budget
      hF hzi (hz i).2.1 (by positivity : 0 < s i / 64)
      (by linarith only [hcap i] : s i / 64 ≤ 2) hreg
    have hlow' : ENNReal.ofReal (s i / 12800) ^ k ≤ μ (ball (p i) (s i)) := by
      calc
        ENNReal.ofReal (s i / 12800) ^ k =
            ENNReal.ofReal ((s i / 64) / 200) ^ k :=
          congrArg (fun t : ℝ => ENNReal.ofReal t ^ k) (by ring)
        _ ≤ ν (K ∩ ball (z i) (s i / 64)) := hlow
        _ ≤ μ (ball (p i) (s i)) := by
          change _ ≤ ν.restrict T (ball (p i) (s i))
          rw [Measure.restrict_apply measurableSet_ball]
          exact measure_mono (fun _ hy => ⟨hsmall hy.2, hy.1, hcollar hy.2⟩)
    have hscale : ENNReal.ofReal (s i) =
        ENNReal.ofReal (12800 : ℝ) * ENNReal.ofReal (s i / 12800) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12800)]
      congr 1
      ring
    calc
      ENNReal.ofReal (s i) ^ k =
          (12800 : ℝ≥0∞) ^ k * ENNReal.ofReal (s i / 12800) ^ k := by
        rw [hscale, mul_pow, ENNReal.ofReal_ofNat]
      _ ≤ (12800 : ℝ≥0∞) ^ k * μ (ball (p i) (s i)) := mul_le_mul' le_rfl hlow'
  have hsum : ∑' i, μ (ball (p i) (s i)) ≤ μ univ :=
    tsum_measure_le_measure_univ (fun _ => measurableSet_ball.nullMeasurableSet)
      (fun _ _ hij => (hdisj hij).aedisjoint)
  calc
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
        ∑' i, (12800 : ℝ≥0∞) ^ k * μ (ball (p i) (s i)) :=
      ENNReal.tsum_le_tsum hpoint
    _ = (12800 : ℝ≥0∞) ^ k * ∑' i, μ (ball (p i) (s i)) := ENNReal.tsum_mul_left
    _ ≤ (12800 : ℝ≥0∞) ^ k * μ univ := mul_le_mul' le_rfl hsum
    _ = (12800 : ℝ≥0∞) ^ k * ν T := by rw [Measure.restrict_apply_univ]
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul' le_rfl htotal


/-- The original half-ball packing follows by restriction to its collar. -/
theorem tsum_pow_le_of_disjoint_balls_half_meet_limitMap
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hupper : ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : E) (33 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)
    {I : Type*} (p : I → E) (s : I → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (ball (p i) (s i)) (ball (p j) (s j))))
    (hmeet : ∀ i, (ball (p i) (s i / 2) ∩
      (range (D.limitMap hF) ∩ ball (0 : E) (1 / 2))).Nonempty)
    (hcap : ∀ i, s i ≤ 1) :
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      (12800 : ℝ≥0∞) ^ k *
        ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
          (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k := by
  simpa only [show (1 / 2 : ℝ) + 1 / 64 = 33 / 64 by norm_num] using
    D.tsum_pow_le_of_disjoint_balls_half_meet_limitMap_in_ball
      hF hreg U hr₀ (1 / 2) (by norm_num) (by norm_num)
      (by simpa only [show (1 / 2 : ℝ) + 1 / 64 = 33 / 64 by norm_num] using hupper)
      p s hdisj hmeet hcap

end Reifenberg.CutoffData
end

/-!
# Physical packing for the same constructed annular carrier

The proof uses the same D/hF and its actual
collar upper mass; it neither constructs another family nor assumes packing.
The interior harmonic producer supplies the precise upper-mass input of the
second theorem. Its arbitrary-index tests meet the actual physical carrier.
No terminal-marker or positive-tube covering claim is made.

Sources: Chow--Jiang--Naber, Chapter6, `c:reifenberg:all_positive_lower_mass`,
and Chapter9, `p:annular_decomp:gram_actual_dini_rectifiability`, with the
collar extension of that same construction.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Fourfold similarity transports packing into an original-center window.
The numerical window condition places its carrier points in the normalized
inner ball. Test centers may be off the carrier; the index type is arbitrary.
Containment in B4 supplies the radius cap, not a packing assumption. -/
theorem tsum_pow_le_of_disjoint_balls_half_meet_fourfold_limitMap_in_ball
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (bWindow Rwin : ℝ) (hb0 : 0 ≤ bWindow) (hb1 : bWindow ≤ 1)
    (hRwin : Rwin + 1 ≤ 4 * bWindow)
    (hupper : ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : E) (bWindow + 1 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)
    (o a : E) (ha : a ∈ ball o 1)
    {I : Type*} (p : I → E) (s : I → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (ball (p i) (s i)) (ball (p j) (s j))))
    (hmeet : ∀ i, (ball (p i) (s i / 2) ∩
      (range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball o Rwin)).Nonempty)
    (hwindow : ∀ i, ball (p i) (s i) ⊆ ball o 4) :
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      (51200 : ℝ≥0∞) ^ k *
        ENNReal.ofReal ((1 + 4 * (bWindow + 1 / 64) / r₀) ^ finrank ℝ E) *
          (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k := by
  classical
  let φ : E → E := fun z => a + (4 : ℝ) • z
  let pn : I → E := fun i => (1 / 4 : ℝ) • (p i - a)
  let sn : I → ℝ := fun i => s i / 4
  have hdist (z w : E) : dist (φ z) (φ w) = 4 * dist z w := by
    simp only [φ, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
    norm_num
  have hcenter (i : I) : φ (pn i) = p i := by
    simp [φ, pn, smul_smul, sub_eq_add_neg]
  have hs (i : I) : 0 < s i := by
    obtain ⟨z, hz, _⟩ := hmeet i
    change dist z (p i) < s i / 2 at hz
    linarith only [hz, dist_nonneg (x := z) (y := p i)]
  have hcap (i : I) : sn i ≤ 1 := by
    have hh := diam_mono (hwindow i) isBounded_ball
    rw [diam_ball_eq (p i) (hs i).le, diam_ball_eq o (by norm_num : (0 : ℝ) ≤ 4)] at hh
    dsimp only [sn]
    linarith only [hh]
  have hball (i : I) {z : E} (hz : z ∈ ball (pn i) (sn i)) :
      φ z ∈ ball (p i) (s i) := by
    change dist z (pn i) < s i / 4 at hz
    change dist (φ z) (p i) < s i
    rw [← hcenter i, hdist]
    linarith only [hz]
  have hdisjN : Pairwise (fun i j => Disjoint (ball (pn i) (sn i))
      (ball (pn j) (sn j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact Set.disjoint_left.mp (hdisj hij) (hball i hzi) (hball j hzj)
  have hmeetN : ∀ i, (ball (pn i) (sn i / 2) ∩
      (range (D.limitMap hF) ∩ ball (0 : E) bWindow)).Nonempty := by
    intro i
    obtain ⟨y, hyhalf, ⟨v, hv⟩, hyo⟩ := hmeet i
    have hya : dist y a < Rwin + 1 := by
      have hy0 : dist y o < Rwin := hyo
      have ha0 : dist a o < 1 := ha
      have ht := dist_triangle y o a
      rw [dist_comm o a] at ht
      linarith only [hy0, ha0, ht]
    have hvdist : dist y a = 4 * dist (D.limitMap hF v) 0 := by
      rw [← hv, dist_eq_norm, add_sub_cancel_left, norm_smul, dist_zero_right]
      norm_num
    refine ⟨D.limitMap hF v, ?_, ⟨v, rfl⟩, ?_⟩
    · have hy' : dist y (p i) < s i / 2 := hyhalf
      have heq : dist y (p i) = 4 * dist (D.limitMap hF v) (pn i) := by
        rw [← hv, ← hcenter i]
        exact hdist _ _
      rw [heq] at hy'
      change dist (D.limitMap hF v) (pn i) < (s i / 4) / 2
      linarith only [hy']
    · change dist (D.limitMap hF v) 0 < bWindow
      rw [hvdist] at hya
      linarith only [hya, hRwin]
  have hpack := D.tsum_pow_le_of_disjoint_balls_half_meet_limitMap_in_ball
    hF hreg U hr₀ bWindow hb0 hb1 hupper pn sn hdisjN hmeetN hcap
  have hscale (i : I) : ENNReal.ofReal (s i) ^ k =
      (4 : ℝ≥0∞) ^ k * ENNReal.ofReal (sn i) ^ k := by
    have heq : s i = 4 * sn i := by dsimp only [sn]; ring
    rw [heq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_pow]
    norm_num
  have hfactor : (4 : ℝ≥0∞) ^ k * (12800 : ℝ≥0∞) ^ k = (51200 : ℝ≥0∞) ^ k := by
    rw [← mul_pow]
    norm_num
  calc
    ∑' i, ENNReal.ofReal (s i) ^ k =
        (4 : ℝ≥0∞) ^ k * ∑' i, ENNReal.ofReal (sn i) ^ k := by
      simp_rw [hscale]
      exact ENNReal.tsum_mul_left
    _ ≤ (4 : ℝ≥0∞) ^ k *
        ((12800 : ℝ≥0∞) ^ k *
          ENNReal.ofReal ((1 + 4 * (bWindow + 1 / 64) / r₀) ^ finrank ℝ E) *
            (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k) := mul_le_mul' le_rfl hpack
    _ = _ := by simp only [← mul_assoc, hfactor]


/-- The original unit-ball result uses the half-ball normalized window. -/
theorem tsum_pow_le_of_disjoint_balls_half_meet_fourfold_limitMap
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hupper : ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : E) (33 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)
    (o a : E) (ha : a ∈ ball o 1)
    {I : Type*} (p : I → E) (s : I → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (ball (p i) (s i)) (ball (p j) (s j))))
    (hmeet : ∀ i, (ball (p i) (s i / 2) ∩
      (range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball o 1)).Nonempty)
    (hwindow : ∀ i, ball (p i) (s i) ⊆ ball o 4) :
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      (51200 : ℝ≥0∞) ^ k *
        ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
          (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k := by
  simpa only [show (1 / 2 : ℝ) + 1 / 64 = 33 / 64 by norm_num] using
    D.tsum_pow_le_of_disjoint_balls_half_meet_fourfold_limitMap_in_ball
      hF hreg U hr₀ (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [show (1 / 2 : ℝ) + 1 / 64 = 33 / 64 by norm_num] using hupper)
      o a ha p s hdisj hmeet hwindow


/-- The outer collar controls tests meeting the actual carrier in the original B2. -/
theorem tsum_pow_le_of_disjoint_balls_half_meet_fourfold_limitMap_in_original_two_ball
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hupper : ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : E) (49 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)
    (o a : E) (ha : a ∈ ball o 1)
    {I : Type*} (p : I → E) (s : I → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (ball (p i) (s i)) (ball (p j) (s j))))
    (hmeet : ∀ i, (ball (p i) (s i / 2) ∩
      (range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball o 2)).Nonempty)
    (hwindow : ∀ i, ball (p i) (s i) ⊆ ball o 4) :
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      (51200 : ℝ≥0∞) ^ k *
        ENNReal.ofReal ((1 + 4 * (49 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
          (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k := by
  simpa only [show (3 / 4 : ℝ) + 1 / 64 = 49 / 64 by norm_num] using
    D.tsum_pow_le_of_disjoint_balls_half_meet_fourfold_limitMap_in_ball
      hF hreg U hr₀ (3 / 4) 2 (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [show (3 / 4 : ℝ) + 1 / 64 = 49 / 64 by norm_num] using hupper)
      o a ha p s hdisj hmeet hwindow

/-- The precise collar estimate returned by the interior harmonic producer
implies physical packing for the SAME data. No harmonic input is repeated here:
its genuine geometric conclusions are the only inputs used in this application. -/
theorem tsum_pow_le_of_disjoint_balls_half_meet_fourfold_limitMap_of_collar_bound
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (hupper : ∀ z ∈ range (D.limitMap hF), z ∈ ball (0 : E) (33 / 64) →
      ∀ r : ℝ, 0 < r → r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ 2 * ENNReal.ofReal (3200 * r) ^ k)
    (o a : E) (ha : a ∈ ball o 1)
    {I : Type*} (p : I → E) (s : I → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (ball (p i) (s i)) (ball (p j) (s j))))
    (hmeet : ∀ i, (ball (p i) (s i / 2) ∩
      (range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball o 1)).Nonempty)
    (hwindow : ∀ i, ball (p i) (s i) ⊆ ball o 4) :
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      (51200 : ℝ≥0∞) ^ k *
        ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
          (2 * (3200 : ℝ≥0∞) ^ k) * ENNReal.ofReal r₀ ^ k := by
  dsimp only
  apply D.tsum_pow_le_of_disjoint_balls_half_meet_fourfold_limitMap
    hF hreg (2 * 3200 ^ k) (by positivity) ?_ o a ha p s hdisj hmeet hwindow
  intro z hz r hr hrcap
  have hh := hupper z hz.1 hz.2 r hr hrcap
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3200),
    ENNReal.ofReal_ofNat, mul_pow, mul_assoc] using hh

end Reifenberg.CutoffData
end

/-!
# Dimension-only physical carrier packing

The admissible seed bounds the family rank by the ambient dimension.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The collar supplied by the harmonic construction gives a constant depending
only on ambient dimension, for arbitrary disjoint tests meeting its carrier. -/
theorem tsum_pow_le_dimensional_of_disjoint_balls_half_meet_fourfold_limitMap
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (hupper : ∀ z ∈ range (D.limitMap hF), z ∈ ball (0 : E) (33 / 64) →
      ∀ r : ℝ, 0 < r → r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ 2 * ENNReal.ofReal (3200 * r) ^ k)
    (o a : E) (ha : a ∈ ball o 1)
    {I : Type*} (p : I → E) (s : I → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (ball (p i) (s i)) (ball (p j) (s j))))
    (hmeet : ∀ i, (ball (p i) (s i / 2) ∩
      (range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball o 1)).Nonempty)
    (hwindow : ∀ i, ball (p i) (s i) ⊆ ball o 4) :
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      2 * ENNReal.ofReal
        ((163840000 * (1 + 4 * (33 / 64 : ℝ) / r₀)) ^ finrank ℝ E) := by
  have hk : k ≤ finrank ℝ E := by
    have hseed := hF.seed_scale_properties
    have hdim := hF.dimension 0 (mem_ball_self (by norm_num)) ((c 0 + 2) / 2)
      (by linarith only [hseed.1]) hseed.2.1.le hseed.2.2.1.le
    exact hdim.2.symm.trans_le (Submodule.finrank_le _)
  let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
  let T : ℝ := 1 + 4 * (33 / 64 : ℝ) / r₀
  have hr₀1 : r₀ ≤ 1 := by norm_num [r₀]
  have hrad : ENNReal.ofReal r₀ ^ k ≤ (1 : ℝ≥0∞) := by
    apply pow_le_one₀ zero_le
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr₀1
  have hdim : (163840000 : ℝ≥0∞) ^ k ≤
      (163840000 : ℝ≥0∞) ^ finrank ℝ E :=
    pow_le_pow_right₀ (by norm_num) hk
  have hfactor : (51200 : ℝ≥0∞) ^ k * (3200 : ℝ≥0∞) ^ k =
      (163840000 : ℝ≥0∞) ^ k := by
    rw [← mul_pow]
    norm_num
  have hpack := D.tsum_pow_le_of_disjoint_balls_half_meet_fourfold_limitMap_of_collar_bound
    hF hreg hupper o a ha p s hdisj hmeet hwindow
  change (∑' i, ENNReal.ofReal (s i) ^ k) ≤
    (51200 : ℝ≥0∞) ^ k * ENNReal.ofReal (T ^ finrank ℝ E) *
      (2 * (3200 : ℝ≥0∞) ^ k) * ENNReal.ofReal r₀ ^ k at hpack
  change (∑' i, ENNReal.ofReal (s i) ^ k) ≤
    2 * ENNReal.ofReal ((163840000 * T) ^ finrank ℝ E)
  refine hpack.trans ?_
  calc
    (51200 : ℝ≥0∞) ^ k * ENNReal.ofReal (T ^ finrank ℝ E) *
        (2 * (3200 : ℝ≥0∞) ^ k) * ENNReal.ofReal r₀ ^ k =
        2 * ((51200 : ℝ≥0∞) ^ k * (3200 : ℝ≥0∞) ^ k) *
          ENNReal.ofReal (T ^ finrank ℝ E) * ENNReal.ofReal r₀ ^ k := by ring
    _ = 2 * (163840000 : ℝ≥0∞) ^ k * ENNReal.ofReal (T ^ finrank ℝ E) *
        ENNReal.ofReal r₀ ^ k := by rw [hfactor]
    _ ≤ 2 * (163840000 : ℝ≥0∞) ^ finrank ℝ E *
        ENNReal.ofReal (T ^ finrank ℝ E) * 1 :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hdim) le_rfl) hrad
    _ = 2 * ENNReal.ofReal ((163840000 * T) ^ finrank ℝ E) := by
      rw [mul_one, mul_pow, ENNReal.ofReal_mul (by positivity :
        (0 : ℝ) ≤ (163840000 : ℝ) ^ finrank ℝ E),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 163840000),
        ENNReal.ofReal_ofNat]
      ring

end Reifenberg.CutoffData
end

/-!
# Cutoff-displaced packing near the same actual limit image

The same
stopping budget supplies all lower mass, and the same actual collar estimate
supplies total mass by an internal finite cover. No test half-ball meeting the
carrier is assumed. The inner window 129/256 leaves room for witness radius
1/100 inside the measured 33/64 collar, and includes the physical unit-target
tube after fourfold normalization at a unit-ball anchor.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Actual collar mass and the stopping-budget lower bound control disjoint
parent balls displaced by at most one hundredth of the cutoff at their SAME
actual-image witnesses. The cutoff/radius ratio remains explicit. -/
theorem tsum_pow_le_of_cutoff_displaced_limitMap_centers
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (hc : LipschitzWith 2 c) (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hupper : ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : E) (33 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)
    {J : Type*} (y x : J → E) (s : J → ℝ) {A : ℝ} (hA : 10 ≤ A)
    (hs : ∀ i, 0 < s i) (hcap : ∀ i, s i ≤ 1)
    (hx : ∀ i, x i ∈ range (D.limitMap hF) ∩ ball (0 : E) (129 / 256))
    (hbound : ∀ i, c (x i) ≤ A * s i)
    (hoff : ∀ i, dist (y i) (x i) ≤ c (x i) / 100)
    (hdisj : Pairwise (fun i j =>
      Disjoint (ball (y i) (s i / 5)) (ball (y j) (s j / 5)))) :
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      (20000 : ℝ≥0∞) ^ k *
        ENNReal.ofReal (1 + (1 + 10 * (A + 1) ^ 2) ^ finrank ℝ E) *
          ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
            (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k := by
  let K := range (D.limitMap hF)
  let V := ball (0 : E) (33 / 64)
  let ν : Measure E := Measure.sphericalHausdorffMeasure k
  let μ := ν.restrict (K ∩ V)
  have hball : ∀ z ∈ K ∩ V,
      μ (ball z r₀) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k := by
    intro z hz
    change ν.restrict (K ∩ V) (ball z r₀) ≤ _
    rw [Measure.restrict_apply measurableSet_ball]
    have hsub : ball z r₀ ∩ (K ∩ V) ⊆ K ∩ ball z r₀ :=
      fun _ hw => ⟨hw.2.1, hw.1⟩
    exact (measure_mono hsub).trans (hupper z hz r₀ hr₀ le_rfl)
  have htotal : ν (K ∩ V) ≤
      ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
        ((U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k) := by
    have hh := MeasureTheory.measure_inter_ball_le_of_internal_ball_bound
      μ K (0 : E) (by norm_num : (0 : ℝ) ≤ 33 / 64) hr₀
      ((U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k) hball
    change μ (K ∩ V) ≤ _ at hh
    simpa only [μ, Measure.restrict_apply_self] using hh
  have hlower : ∀ z ∈ K ∩ V, ∀ t : ℝ, 0 < t → t ≤ 2 → ball z t ⊆ V →
      ENNReal.ofReal (t / 200) ^ k ≤ ν (K ∩ ball z t) := by
    intro z hz t ht ht2 _htV
    have hz1 : z ∈ ball (0 : E) 1 :=
      ball_subset_ball (by norm_num : (33 / 64 : ℝ) ≤ 1) hz.2
    exact D.pow_le_sphericalHausdorffMeasure_limitMap_inter_ball_of_stopping_budget
      hF hz1 hz.1 ht ht2 hreg
  have hwindow (i : J) : ball (x i) (s i / 100) ⊆ V := by
    intro z hz
    have hzi : dist z (x i) < s i / 100 := hz
    have hxi : dist (x i) 0 < 129 / 256 := (hx i).2
    exact (dist_triangle z (x i) 0).trans_lt
      (by have hh := hcap i; linarith only [hzi, hxi, hh])
  have hpack := Metric.tsum_pow_le_of_cutoff_displaced_centers ν K V k
    (β := 200) (r₀ := 2) (L := A) (by norm_num) hA _ htotal hlower c hc y x s hs
    (fun i => (hx i).1)
    (fun i => by have hh := hcap i; linarith only [hh]) hwindow hbound hoff hdisj
  have hnum : ENNReal.ofReal (100 * 200 : ℝ) = (20000 : ℝ≥0∞) := by norm_num
  simpa only [hnum, mul_assoc] using hpack

end Reifenberg.CutoffData
end

/-!
# Fourfold normalization of actual cutoff-displaced packing

This is a coordinate adapter of the
same actual D/hF estimate. The physical cutoff is 4*c((w-a)/4), so neither
another cutoff nor another range is chosen. The parent test half-balls need
not meet the carrier. No terminal selection or terminal covering is asserted.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The same actual carrier controls physically displaced centers after the
fourfold annular normalization. The witnesses lie in the physical inner collar;
the test centers may lie off the carrier. All constants are finite, and the
index type is arbitrary. -/
theorem tsum_pow_le_of_cutoff_displaced_fourfold_limitMap_centers
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (hc : LipschitzWith 2 c) (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hupper : ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : E) (33 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)
    (a : E) {J : Type*} (y x : J → E) (s : J → ℝ) {A : ℝ} (hA : 10 ≤ A)
    (hs : ∀ i, 0 < s i) (hcap : ∀ i, s i ≤ 4)
    (hx : ∀ i, x i ∈
      range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball a (129 / 64))
    (hbound : ∀ i, 4 * c ((1 / 4 : ℝ) • (x i - a)) ≤ A * s i)
    (hoff : ∀ i, dist (y i) (x i) ≤ (4 * c ((1 / 4 : ℝ) • (x i - a))) / 100)
    (hdisj : Pairwise (fun i j =>
      Disjoint (ball (y i) (s i / 5)) (ball (y j) (s j / 5)))) :
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      (80000 : ℝ≥0∞) ^ k *
        ENNReal.ofReal (1 + (1 + 10 * (A + 1) ^ 2) ^ finrank ℝ E) *
          ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
            (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k := by
  let φ : E → E := fun z => a + (4 : ℝ) • z
  let yn : J → E := fun i => (1 / 4 : ℝ) • (y i - a)
  let xn : J → E := fun i => (1 / 4 : ℝ) • (x i - a)
  let sn : J → ℝ := fun i => s i / 4
  have hdist (z w : E) : dist (φ z) (φ w) = 4 * dist z w := by
    simp only [φ, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
    norm_num
  have hyid (i : J) : φ (yn i) = y i := by
    simp [φ, yn, smul_smul, sub_eq_add_neg]
  have hxid (i : J) : φ (xn i) = x i := by
    simp [φ, xn, smul_smul, sub_eq_add_neg]
  have hxn (i : J) : xn i ∈ range (D.limitMap hF) ∩ ball (0 : E) (129 / 256) := by
    obtain ⟨⟨v, hv⟩, hxi⟩ := hx i
    have hveq : xn i = D.limitMap hF v := by
      dsimp only [xn]
      rw [← hv]
      simp only [add_sub_cancel_left, smul_smul,
        show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul]
    refine ⟨⟨v, hveq.symm⟩, ?_⟩
    have hscale : dist (x i) a = 4 * dist (xn i) 0 := by
      simpa only [hxid, φ, smul_zero, add_zero] using hdist (xn i) 0
    have hh : dist (x i) a < 129 / 64 := hxi
    rw [hscale] at hh
    change dist (xn i) 0 < 129 / 256
    linarith only [hh]
  have hsn (i : J) : 0 < sn i := by
    dsimp only [sn]
    exact div_pos (hs i) (by norm_num)
  have hcapn (i : J) : sn i ≤ 1 := by
    dsimp only [sn]
    linarith only [hcap i]
  have hboundn (i : J) : c (xn i) ≤ A * sn i := by
    have hh := hbound i
    change 4 * c (xn i) ≤ A * s i at hh
    dsimp only [sn]
    linarith only [hh]
  have hoffn (i : J) : dist (yn i) (xn i) ≤ c (xn i) / 100 := by
    have hh := hoff i
    change dist (y i) (x i) ≤ 4 * c (xn i) / 100 at hh
    rw [← hyid i, ← hxid i, hdist] at hh
    linarith only [hh]
  have hball (i : J) {z : E} (hz : z ∈ ball (yn i) (sn i / 5)) :
      φ z ∈ ball (y i) (s i / 5) := by
    change dist z (yn i) < (s i / 4) / 5 at hz
    change dist (φ z) (y i) < s i / 5
    rw [← hyid i, hdist]
    linarith only [hz]
  have hdisjn : Pairwise (fun i j =>
      Disjoint (ball (yn i) (sn i / 5)) (ball (yn j) (sn j / 5))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact Set.disjoint_left.mp (hdisj hij) (hball i hzi) (hball j hzj)
  have hpack := D.tsum_pow_le_of_cutoff_displaced_limitMap_centers
    hF hreg hc U hr₀ hupper yn xn sn hA hsn hcapn hxn hboundn hoffn hdisjn
  have hscale (i : J) : ENNReal.ofReal (s i) ^ k =
      (4 : ℝ≥0∞) ^ k * ENNReal.ofReal (sn i) ^ k := by
    have heq : s i = 4 * sn i := by dsimp only [sn]; ring
    rw [heq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_pow]
    norm_num
  have hfactor : (4 : ℝ≥0∞) ^ k * (20000 : ℝ≥0∞) ^ k =
      (80000 : ℝ≥0∞) ^ k := by
    rw [← mul_pow]
    norm_num
  calc
    ∑' i, ENNReal.ofReal (s i) ^ k =
        (4 : ℝ≥0∞) ^ k * ∑' i, ENNReal.ofReal (sn i) ^ k := by
      simp_rw [hscale]
      exact ENNReal.tsum_mul_left
    _ ≤ (4 : ℝ≥0∞) ^ k *
        ((20000 : ℝ≥0∞) ^ k *
          ENNReal.ofReal (1 + (1 + 10 * (A + 1) ^ 2) ^ finrank ℝ E) *
            ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
              (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k) := mul_le_mul' le_rfl hpack
    _ = _ := by simp only [← mul_assoc, hfactor]

end Reifenberg.CutoffData
end

/-!
# Content of finitely colored cutoff-displaced parent balls

The colors are the actual selected-center sets; within each color the selected
closed half-balls are disjoint. The two class bounds use the same D, hF, cutoff,
carrier and upper mass hypothesis. Their constants remain separate: the high
class uses 400 and therefore has no dependence on the low-radius parameter.

The arbitrary-index sums count colored labels, including any point selected in
more than one color. No covering, terminal classification or marker conclusion
is asserted here. The assigned-radius selection theorem separately supplies
countability and coverage; neither is needed to prove these content estimates.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section

private theorem colored_tsum_le_of_color_bound
    {N d : ℕ} (hN : N ≤ 5 ^ d) {β : Fin N → Type*}
    (f : ∀ i, β i → ℝ≥0∞) (B : ℝ≥0∞)
    (hB : ∀ i, ∑' j, f i j ≤ B) :
    ∑' p : Sigma β, f p.1 p.2 ≤ (5 : ℝ≥0∞) ^ d * B := by
  classical
  rw [ENNReal.tsum_sigma]
  calc
    ∑' i, ∑' j, f i j ≤ ∑' _i : Fin N, B := ENNReal.tsum_le_tsum hB
    _ = (N : ℝ≥0∞) * B := by simp [tsum_fintype]
    _ ≤ (5 : ℝ≥0∞) ^ d * B :=
      mul_le_mul' (by exact_mod_cast hN) le_rfl

private theorem colored_witness_mem_physical_collar
    {E : Type*} [PseudoMetricSpace E] {o a y z : E} {q : ℝ}
    (ha : a ∈ ball o 1) (hy : y ∈ ball o 1)
    (hcap : q ≤ 2 * (1 / (10 : ℝ) ^ 16)) (hoff : dist y z ≤ q / 100) :
    z ∈ ball a (129 / 64) := by
  have hsmall : q / 100 < 1 / 64 := by
    have hh := div_le_div_of_nonneg_right hcap (by norm_num : (0 : ℝ) ≤ 100)
    exact hh.trans_lt (by norm_num)
  have ha' : dist o a < 1 := by simpa only [mem_ball, dist_comm] using ha
  have hy' : dist y o < 1 := hy
  have hoff' : dist z y ≤ q / 100 := by simpa only [dist_comm] using hoff
  change dist z a < 129 / 64
  calc
    dist z a ≤ dist z y + dist y a := dist_triangle z y a
    _ ≤ dist z y + (dist y o + dist o a) :=
      add_le_add le_rfl (dist_triangle y o a)
    _ < 129 / 64 := by linarith only [hoff', hsmall, hy', ha']

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The selected high- and low-class parent balls have separate explicit
content bounds on the same actual fourfold carrier. In particular, the high
constant is independent of the low-radius parameter rho. The two classes may
overlap, and the index within each color is arbitrary. -/
theorem high_low_tsum_pow_le_of_colored_cutoff_displaced_fourfold_centers
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (hc : LipschitzWith 2 c) (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hupper : ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : E) (33 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)
    (o a : E) (ha : a ∈ ball o 1)
    (S H T : Set E) (hS : S ⊆ ball o 1)
    {N : ℕ} (hN : N ≤ 5 ^ finrank ℝ E) (J : Fin N → Set E)
    (hJ : ∀ i, J i ⊆ S) (x : E → E) (s : E → ℝ)
    (hs : ∀ y ∈ S, 0 < s y) (hcap : ∀ y ∈ S, s y ≤ 4)
    (hx : ∀ y ∈ S, x y ∈ range (fun v => a + (4 : ℝ) • D.limitMap hF v))
    (hcut : ∀ y ∈ S, 4 * c ((1 / 4 : ℝ) • (x y - a)) ≤
      2 * (1 / (10 : ℝ) ^ 16))
    (hoff : ∀ y ∈ S, dist y (x y) ≤
      (4 * c ((1 / 4 : ℝ) • (x y - a))) / 100)
    (hdisj : ∀ i, (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2)))
    (hhigh : ∀ y ∈ S ∩ H, 4 * c ((1 / 4 : ℝ) • (x y - a)) ≤ 400 * s y)
    {rho : ℝ} (hrho : 0 < rho) (hrhocap : rho ≤ 1 / 32)
    (hlow : ∀ y ∈ S ∩ T,
      s y = ((4 * c ((1 / 4 : ℝ) • (x y - a))) / 50) * rho) :
    let C : ℝ → ℝ≥0∞ := fun A =>
      (5 : ℝ≥0∞) ^ finrank ℝ E *
        ((80000 : ℝ≥0∞) ^ k *
          ENNReal.ofReal (1 + (1 + 10 * (A + 1) ^ 2) ^ finrank ℝ E) *
            ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
              (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k)
    (∑' p : Σ i : Fin N, {y : E // y ∈ J i ∩ H}, ENNReal.ofReal (s p.2.1) ^ k ≤
      C 400) ∧
    (∑' p : Σ i : Fin N, {y : E // y ∈ J i ∩ T}, ENNReal.ofReal (s p.2.1) ^ k ≤
      C (50 / rho)) := by
  classical
  dsimp only
  let B : ℝ → ℝ≥0∞ := fun A =>
    (80000 : ℝ≥0∞) ^ k *
      ENNReal.ofReal (1 + (1 + 10 * (A + 1) ^ 2) ^ finrank ℝ E) *
        ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
          (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k
  have hcolor (Q : Set E) (A : ℝ) (hA : 10 ≤ A)
      (hbound : ∀ y ∈ S ∩ Q, 4 * c ((1 / 4 : ℝ) • (x y - a)) ≤ A * s y)
      (i : Fin N) :
      ∑' y : {y : E // y ∈ J i ∩ Q}, ENNReal.ofReal (s y.1) ^ k ≤ B A := by
    have hmem (y : {y : E // y ∈ J i ∩ Q}) : y.1 ∈ S := hJ i y.2.1
    have hsub (y : {y : E // y ∈ J i ∩ Q}) :
        ball y.1 (s y.1 / 5) ⊆ closedBall y.1 (s y.1 / 2) := by
      have hsy := hs y.1 (hmem y)
      exact (ball_subset_ball (by linarith only [hsy])).trans ball_subset_closedBall
    refine D.tsum_pow_le_of_cutoff_displaced_fourfold_limitMap_centers
      hF hreg hc U hr₀ hupper a
      (fun y : {y : E // y ∈ J i ∩ Q} => y.1)
      (fun y => x y.1) (fun y => s y.1) hA
      (fun y => hs y.1 (hmem y)) (fun y => hcap y.1 (hmem y))
      (fun y => ⟨hx y.1 (hmem y),
        colored_witness_mem_physical_collar ha (hS (hmem y))
          (hcut y.1 (hmem y)) (hoff y.1 (hmem y))⟩)
      (fun y => hbound y.1 ⟨hmem y, y.2.2⟩)
      (fun y => hoff y.1 (hmem y)) ?_
    intro y z hyz
    have hneq : y.1 ≠ z.1 := fun h => hyz (Subtype.ext h)
    exact (hdisj i y.2.1 z.2.1 hneq).mono (hsub y) (hsub z)
  have hsum (Q : Set E) (A : ℝ) (hA : 10 ≤ A)
      (hbound : ∀ y ∈ S ∩ Q, 4 * c ((1 / 4 : ℝ) • (x y - a)) ≤ A * s y) :
      ∑' p : Σ i : Fin N, {y : E // y ∈ J i ∩ Q}, ENNReal.ofReal (s p.2.1) ^ k ≤
        (5 : ℝ≥0∞) ^ finrank ℝ E * B A :=
    colored_tsum_le_of_color_bound hN
      (fun (i : Fin N) (y : {y : E // y ∈ J i ∩ Q}) =>
        ENNReal.ofReal (s y.1) ^ k) (B A) (hcolor Q A hA hbound)
  refine ⟨hsum H 400 (by norm_num) hhigh, ?_⟩
  apply hsum T (50 / rho)
  · apply (le_div_iff₀ hrho).mpr
    linarith only [hrhocap]
  · intro y hy
    have heq := hlow y hy
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hrho).mpr
    nlinarith only [heq]

end Reifenberg.CutoffData
end

/-!
# Finite parent markers on the same physical limit carrier

The actual stopping-budget
lower mass and collar upper mass discharge the generic measure hypotheses.
We use the pushforward of the SAME normalized spherical measure under the
fourfold homeomorphism, without any carrier measurability assumption. Its
physical lower-mass constant is 800. This is not an identification of an old
and new carrier, or a terminal-cover construction.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The same actual D supplies marker-union packing from its stopping budget,
collar upper mass, and the natural parent inventories and displacements. -/
theorem tsum_pow_le_of_tests_meet_fourfold_limitMap_parent_markers
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hupper : ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : E) (33 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)
    (a : E) {P I : Type*} (y x : P → E) (s : P → ℝ) (Q : P → Finset E) (N : ℕ)
    (hs : ∀ p, 0 < s p) (hQ : ∀ p, (Q p : Set E) ⊆ ball (y p) (s p))
    (hcard : ∀ p, (Q p).card ≤ N) {Coff : ℝ} (hCoff : 0 ≤ Coff)
    (hoff : ∀ p, dist (y p) (x p) ≤ Coff * s p)
    (hx : ∀ p, x p ∈
      range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball a (129 / 64))
    (z : I → E) (t : I → ℝ) (hcap : ∀ i, t i ≤ 4)
    (hdisj : Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))))
    (hmeet : ∀ i, (ball (z i) (t i / 2) ∩ ⋃ p, (Q p : Set E)).Nonempty) :
    ∑' i, ENNReal.ofReal (t i) ^ k ≤
      (819200 : ℝ≥0∞) ^ k *
        (ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
          (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k) +
        (N : ℝ≥0∞) * ENNReal.ofReal (2 * (16 * (Coff + 1)) + 1) ^ k *
          ∑' p, ENNReal.ofReal (s p) ^ k := by
  classical
  let K₀ := range (D.limitMap hF)
  let V₀ := ball (0 : E) (33 / 64)
  let T₀ := K₀ ∩ V₀
  let ν₀ : Measure E := Measure.sphericalHausdorffMeasure k
  let μ := ν₀.restrict T₀
  let B : ℝ≥0∞ :=
    ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
      (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k
  have hball : ∀ w ∈ K₀ ∩ V₀,
      μ (ball w r₀) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k := by
    intro w hw
    change ν₀.restrict T₀ (ball w r₀) ≤ _
    rw [Measure.restrict_apply measurableSet_ball]
    have hsub : ball w r₀ ∩ T₀ ⊆ K₀ ∩ ball w r₀ :=
      fun _ hv => ⟨hv.2.1, hv.1⟩
    exact (measure_mono hsub).trans (hupper w hw r₀ hr₀ le_rfl)
  have htotal : ν₀ T₀ ≤ B := by
    have hh := MeasureTheory.measure_inter_ball_le_of_internal_ball_bound
      μ K₀ (0 : E) (by norm_num : (0 : ℝ) ≤ 33 / 64) hr₀
      ((U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k) hball
    change μ T₀ ≤ _ at hh
    simpa only [μ, Measure.restrict_apply_self, B, mul_assoc] using hh
  let φ : E ≃ₜ E :=
    (Homeomorph.smulOfNeZero (4 : ℝ) (by norm_num)).trans (Homeomorph.addLeft a)
  have hφ (w : E) : φ w = a + (4 : ℝ) • w := rfl
  have hφzero : φ 0 = a := by simp only [hφ, smul_zero, add_zero]
  have hdist (v w : E) : dist (φ v) (φ w) = 4 * dist v w := by
    simp only [hφ, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
    norm_num
  let K := φ '' T₀
  let V := ball a (33 / 16)
  let ν := ν₀.map φ
  have hmass : ν (K ∩ V) ≤ B := by
    change ν₀.map φ (K ∩ V) ≤ B
    rw [φ.measurableEmbedding.map_apply]
    apply (measure_mono ?_).trans htotal
    intro w hw
    obtain ⟨v, hv, heq⟩ := hw.1
    exact φ.injective heq ▸ hv
  have hlow : ∀ w ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 / 256 → ball w r ⊆ V →
      ENNReal.ofReal (r / 800) ^ k ≤ ν (K ∩ ball w r) := by
    intro w hw r hr hrcap hV
    obtain ⟨v, hv, rfl⟩ := hw
    have hv1 : v ∈ ball (0 : E) 1 :=
      ball_subset_ball (by norm_num : (33 / 64 : ℝ) ≤ 1) hv.2
    have hh := D.pow_le_sphericalHausdorffMeasure_limitMap_inter_ball_of_stopping_budget
      hF hv1 hv.1 (div_pos hr (by norm_num))
      (by linarith only [hrcap] : r / 4 ≤ 2) hreg
    have hb (u : E) (hu : u ∈ ball v (r / 4)) : φ u ∈ ball (φ v) r := by
      change dist (φ u) (φ v) < r
      rw [hdist]
      have hu' : dist u v < r / 4 := hu
      linarith only [hu']
    calc
      ENNReal.ofReal (r / 800) ^ k = ENNReal.ofReal ((r / 4) / 200) ^ k :=
        congrArg (fun t : ℝ => ENNReal.ofReal t ^ k) (by ring)
      _ ≤ ν₀ (K₀ ∩ ball v (r / 4)) := hh
      _ ≤ ν (K ∩ ball (φ v) r) := by
        change _ ≤ ν₀.map φ (K ∩ ball (φ v) r)
        rw [φ.measurableEmbedding.map_apply]
        apply measure_mono
        intro u hu
        have huV : φ u ∈ V := hV (hb u hu.2)
        have hun : u ∈ V₀ := by
          have h : dist (φ u) a < 33 / 16 := huV
          rw [← hφzero, hdist] at h
          change dist u 0 < 33 / 64
          linarith only [h]
        exact ⟨⟨u, ⟨hu.1, hun⟩, rfl⟩, hb u hu.2⟩
  have hxp (p : P) : x p ∈ K := by
    obtain ⟨⟨v, hv⟩, hwindow⟩ := hx p
    have heq : φ (D.limitMap hF v) = x p := hv
    refine ⟨D.limitMap hF v, ⟨⟨v, rfl⟩, ?_⟩, heq⟩
    have hh : dist (x p) a < 129 / 64 := hwindow
    rw [← heq, ← hφzero, hdist] at hh
    change dist (D.limitMap hF v) 0 < 33 / 64
    linarith only [hh]
  have hmargin (p : P) : ball (x p) (1 / 256) ⊆ V := by
    intro w hw
    have hwp : dist w (x p) < 1 / 256 := hw
    have hxa : dist (x p) a < 129 / 64 := (hx p).2
    exact (dist_triangle w (x p) a).trans_lt (by linarith only [hwp, hxa])
  have hpack := Metric.tsum_pow_le_of_tests_meet_parent_marker_union
    ν K V k (β := 800) (by norm_num) B hmass hlow y x s Q N hs hQ hcard
    hCoff hoff hxp hmargin z t hcap hdisj hmeet
  simpa only [show ENNReal.ofReal (1024 * 800 : ℝ) = (819200 : ℝ≥0∞) by norm_num]
    using hpack

/-- Tests meeting either the actual zero-cutoff carrier in the original unit
ball or a finite parent marker union have packing on the same D. -/
theorem tsum_pow_le_of_tests_meet_fourfold_zero_carrier_union_parent_markers
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hupper : ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : E) (33 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)
    (o a : E) (ha : a ∈ ball o 1)
    {P I : Type*} (y x : P → E) (s : P → ℝ) (Q : P → Finset E) (N : ℕ)
    (hs : ∀ p, 0 < s p) (hQ : ∀ p, (Q p : Set E) ⊆ ball (y p) (s p))
    (hcard : ∀ p, (Q p).card ≤ N) {Coff : ℝ} (hCoff : 0 ≤ Coff)
    (hoff : ∀ p, dist (y p) (x p) ≤ Coff * s p)
    (hx : ∀ p, x p ∈
      range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball a (129 / 64))
    (z : I → E) (t : I → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))))
    (hwindow : ∀ i, ball (z i) (t i) ⊆ ball o 4)
    (hmeet : ∀ i, (ball (z i) (t i / 2) ∩
      ((range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball o 1 ∩
        {w | 4 * c ((1 / 4 : ℝ) • (w - a)) = 0}) ∪
          ⋃ p, (Q p : Set E))).Nonempty) :
    let B := ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
      (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k
    ∑' i, ENNReal.ofReal (t i) ^ k ≤
      ((51200 : ℝ≥0∞) ^ k + (819200 : ℝ≥0∞) ^ k) * B +
        (N : ℝ≥0∞) * ENNReal.ofReal (2 * (16 * (Coff + 1)) + 1) ^ k *
          ∑' p, ENNReal.ofReal (s p) ^ k := by
  classical
  dsimp only
  let Z : Set E := range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball o 1 ∩
    {w | 4 * c ((1 / 4 : ℝ) • (w - a)) = 0}
  let C : Set I := {i | (ball (z i) (t i / 2) ∩ Z).Nonempty}
  have ht (i : I) : 0 < t i := by
    obtain ⟨w, hw, _hmem⟩ := hmeet i
    have hh : dist w (z i) < t i / 2 := hw
    linarith only [hh, dist_nonneg (x := w) (y := z i)]
  have hcap (i : I) : t i ≤ 4 := by
    have hh := diam_mono (hwindow i) isBounded_ball
    rw [diam_ball_eq (z i) (ht i).le, diam_ball_eq o (by norm_num : (0 : ℝ) ≤ 4)] at hh
    linarith only [hh]
  have hcarrier := D.tsum_pow_le_of_disjoint_balls_half_meet_fourfold_limitMap
    hF hreg U hr₀ hupper o a ha (fun i : C => z i) (fun i => t i)
    (fun i j hij => hdisj (fun h => hij (Subtype.ext h)))
    (by
      intro i
      obtain ⟨w, hw, hz⟩ := i.property
      exact ⟨w, hw, hz.1⟩)
    (fun i => hwindow i)
  have hmarker := D.tsum_pow_le_of_tests_meet_fourfold_limitMap_parent_markers
    hF hreg U hr₀ hupper a y x s Q N hs hQ hcard hCoff hoff hx
    (fun i : ↥(Cᶜ) => z i) (fun i => t i) (fun i => hcap i)
    (fun i j hij => hdisj (fun h => hij (Subtype.ext h)))
    (by
      intro i
      obtain ⟨w, hw, hz | hq⟩ := hmeet i
      · exact (i.property ⟨w, hw, hz⟩).elim
      · exact ⟨w, hw, hq⟩)
  have hsplit : (∑' i : C, ENNReal.ofReal (t i) ^ k) +
      (∑' i : ↥(Cᶜ), ENNReal.ofReal (t i) ^ k) =
        ∑' i, ENNReal.ofReal (t i) ^ k :=
    ENNReal.summable.tsum_add_tsum_compl
      (f := fun i => ENNReal.ofReal (t i) ^ k) ENNReal.summable
  rw [← hsplit]
  calc
    _ ≤ _ := add_le_add hcarrier hmarker
    _ = _ := by ring


/-- The full zero part in the original B2 and the same finite parent markers
admit arbitrary-index packing. The two collar charges are displayed separately. -/
theorem tsum_pow_le_of_tests_meet_fourfold_zero_carrier_union_parent_markers_in_original_two_ball
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hupper : ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : E) (49 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)
    (o a : E) (ha : a ∈ ball o 1)
    {P I : Type*} (y x : P → E) (s : P → ℝ) (Q : P → Finset E) (N : ℕ)
    (hs : ∀ p, 0 < s p) (hQ : ∀ p, (Q p : Set E) ⊆ ball (y p) (s p))
    (hcard : ∀ p, (Q p).card ≤ N) {Coff : ℝ} (hCoff : 0 ≤ Coff)
    (hoff : ∀ p, dist (y p) (x p) ≤ Coff * s p)
    (hx : ∀ p, x p ∈
      range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball a (129 / 64))
    (z : I → E) (t : I → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))))
    (hwindow : ∀ i, ball (z i) (t i) ⊆ ball o 4)
    (hmeet : ∀ i, (ball (z i) (t i / 2) ∩
      ((range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball o 2 ∩
        {w | 4 * c ((1 / 4 : ℝ) • (w - a)) = 0}) ∪
          ⋃ p, (Q p : Set E))).Nonempty) :
    let Binner := ENNReal.ofReal ((1 + 4 * (33 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
      (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k
    let Bouter := ENNReal.ofReal ((1 + 4 * (49 / 64 : ℝ) / r₀) ^ finrank ℝ E) *
      (U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k
    ∑' i, ENNReal.ofReal (t i) ^ k ≤
      (51200 : ℝ≥0∞) ^ k * Bouter + (819200 : ℝ≥0∞) ^ k * Binner +
        (N : ℝ≥0∞) * ENNReal.ofReal (2 * (16 * (Coff + 1)) + 1) ^ k *
          ∑' p, ENNReal.ofReal (s p) ^ k := by
  classical
  dsimp only
  let Z : Set E := range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball o 2 ∩
    {w | 4 * c ((1 / 4 : ℝ) • (w - a)) = 0}
  let C : Set I := {i | (ball (z i) (t i / 2) ∩ Z).Nonempty}
  have ht (i : I) : 0 < t i := by
    obtain ⟨w, hw, _hmem⟩ := hmeet i
    have hh : dist w (z i) < t i / 2 := hw
    linarith only [hh, dist_nonneg (x := w) (y := z i)]
  have hcap (i : I) : t i ≤ 4 := by
    have hh := diam_mono (hwindow i) isBounded_ball
    rw [diam_ball_eq (z i) (ht i).le, diam_ball_eq o (by norm_num : (0 : ℝ) ≤ 4)] at hh
    linarith only [hh]
  have hcarrier := D.tsum_pow_le_of_disjoint_balls_half_meet_fourfold_limitMap_in_original_two_ball
    hF hreg U hr₀ hupper o a ha (fun i : C => z i) (fun i => t i)
    (fun i j hij => hdisj (fun h => hij (Subtype.ext h)))
    (by
      intro i
      obtain ⟨w, hw, hz⟩ := i.property
      exact ⟨w, hw, hz.1⟩)
    (fun i => hwindow i)
  have hupperInner : ∀ w ∈ range (D.limitMap hF) ∩ ball (0 : E) (33 / 64),
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball w r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
    intro w hw r hr hrcap
    exact hupper w ⟨hw.1, ball_subset_ball (by norm_num) hw.2⟩ r hr hrcap
  have hmarker := D.tsum_pow_le_of_tests_meet_fourfold_limitMap_parent_markers
    hF hreg U hr₀ hupperInner a y x s Q N hs hQ hcard hCoff hoff hx
    (fun i : ↥(Cᶜ) => z i) (fun i => t i) (fun i => hcap i)
    (fun i j hij => hdisj (fun h => hij (Subtype.ext h)))
    (by
      intro i
      obtain ⟨w, hw, hz | hq⟩ := hmeet i
      · exact (i.property ⟨w, hw, hz⟩).elim
      · exact ⟨w, hw, hq⟩)
  have hsplit : (∑' i : C, ENNReal.ofReal (t i) ^ k) +
      (∑' i : ↥(Cᶜ), ENNReal.ofReal (t i) ^ k) =
        ∑' i, ENNReal.ofReal (t i) ^ k :=
    ENNReal.summable.tsum_add_tsum_compl
      (f := fun i => ENNReal.ofReal (t i) ^ k) ENNReal.summable
  rw [← hsplit]
  calc
    _ ≤ _ := add_le_add hcarrier hmarker
    _ = _ := by ring

end Reifenberg.CutoffData
end

/-!
# Dimension-only packing for the full original radius-two carrier

The existing dimensional arithmetic is applied to the new radius-two carrier
bound. Its rank comparison comes from the genuine admissible seed.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The actual outer collar gives a dimensional bound for all disjoint tests
whose half-balls meet the same physical carrier in the original radius-two ball. -/
theorem tsum_pow_le_dimensional_of_disjoint_balls_half_meet_fourfold_limitMap_in_original_two_ball
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (hupper : ∀ z ∈ range (D.limitMap hF), z ∈ ball (0 : E) (49 / 64) →
      ∀ r : ℝ, 0 < r → r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (range (D.limitMap hF) ∩ ball z r) ≤ 2 * ENNReal.ofReal (3200 * r) ^ k)
    (o a : E) (ha : a ∈ ball o 1)
    {I : Type*} (p : I → E) (s : I → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (ball (p i) (s i)) (ball (p j) (s j))))
    (hmeet : ∀ i, (ball (p i) (s i / 2) ∩
      (range (fun v => a + (4 : ℝ) • D.limitMap hF v) ∩ ball o 2)).Nonempty)
    (hwindow : ∀ i, ball (p i) (s i) ⊆ ball o 4) :
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      2 * ENNReal.ofReal
        ((163840000 * (1 + 4 * (49 / 64 : ℝ) / r₀)) ^ finrank ℝ E) := by
  have hk : k ≤ finrank ℝ E := by
    have hseed := hF.seed_scale_properties
    have hdim := hF.dimension 0 (mem_ball_self (by norm_num)) ((c 0 + 2) / 2)
      (by linarith only [hseed.1]) hseed.2.1.le hseed.2.2.1.le
    exact hdim.2.symm.trans_le (Submodule.finrank_le _)
  let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
  let T : ℝ := 1 + 4 * (49 / 64 : ℝ) / r₀
  have hr₀1 : r₀ ≤ 1 := by norm_num [r₀]
  have hrad : ENNReal.ofReal r₀ ^ k ≤ (1 : ℝ≥0∞) := by
    apply pow_le_one₀ zero_le
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr₀1
  have hdim : (163840000 : ℝ≥0∞) ^ k ≤
      (163840000 : ℝ≥0∞) ^ finrank ℝ E :=
    pow_le_pow_right₀ (by norm_num) hk
  have hfactor : (51200 : ℝ≥0∞) ^ k * (3200 : ℝ≥0∞) ^ k =
      (163840000 : ℝ≥0∞) ^ k := by
    rw [← mul_pow]
    norm_num
  have hpack := D.tsum_pow_le_of_disjoint_balls_half_meet_fourfold_limitMap_in_original_two_ball
    hF hreg (2 * 3200 ^ k) (r₀ := r₀) (by positivity) (by
      intro z hz r hr hrcap
      have hh := hupper z hz.1 hz.2 r hr hrcap
      simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3200),
        ENNReal.ofReal_ofNat, mul_pow, mul_assoc] using hh)
    o a ha p s hdisj hmeet hwindow
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat] at hpack
  change (∑' i, ENNReal.ofReal (s i) ^ k) ≤
    (51200 : ℝ≥0∞) ^ k * ENNReal.ofReal (T ^ finrank ℝ E) *
      (2 * (3200 : ℝ≥0∞) ^ k) * ENNReal.ofReal r₀ ^ k at hpack
  change (∑' i, ENNReal.ofReal (s i) ^ k) ≤
    2 * ENNReal.ofReal ((163840000 * T) ^ finrank ℝ E)
  refine hpack.trans ?_
  calc
    (51200 : ℝ≥0∞) ^ k * ENNReal.ofReal (T ^ finrank ℝ E) *
        (2 * (3200 : ℝ≥0∞) ^ k) * ENNReal.ofReal r₀ ^ k =
        2 * ((51200 : ℝ≥0∞) ^ k * (3200 : ℝ≥0∞) ^ k) *
          ENNReal.ofReal (T ^ finrank ℝ E) * ENNReal.ofReal r₀ ^ k := by ring
    _ = 2 * (163840000 : ℝ≥0∞) ^ k * ENNReal.ofReal (T ^ finrank ℝ E) *
        ENNReal.ofReal r₀ ^ k := by rw [hfactor]
    _ ≤ 2 * (163840000 : ℝ≥0∞) ^ finrank ℝ E *
        ENNReal.ofReal (T ^ finrank ℝ E) * 1 :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hdim) le_rfl) hrad
    _ = 2 * ENNReal.ofReal ((163840000 * T) ^ finrank ℝ E) := by
      rw [mul_one, mul_pow, ENNReal.ofReal_mul (by positivity :
        (0 : ℝ) ≤ (163840000 : ℝ) ^ finrank ℝ E),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 163840000),
        ENNReal.ofReal_ofNat]
      ring


end Reifenberg.CutoffData
end
