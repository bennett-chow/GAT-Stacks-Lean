/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.FiniteEmbedding
import HarmonicMaps.Geometry.Reifenberg.SquashDistortion
import HarmonicMaps.Geometry.Reifenberg.ParametrizationHolder
import HarmonicMaps.MeasureTheory.SphericalHausdorff

/-!
# Global transition distortion and one-step finite-image mass transfer

Near pairs use the existing local quadratic estimate at an actual active
center; far pairs use the actual global displacement. The stopping budget
makes each transition 2-Lipschitz on its finite image. The exact image recursion
and inverse distance bound compare mass with the expanded source ball, without
a finite-mass assumption. No uniform iteration or analytic improvement follows.
Source: working2026-10-26-v83, Chapter6, `c:reifenberg:finite_transition_mass`.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

private theorem finite_transition_delta_le_quarter
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) : (δ : ℝ) ≤ 1 / 4 := by
  have hs : (δ : ℝ) ≤ 1 / 100000 := by
    exact_mod_cast Reifenberg.le_of_graphBound_mul_le hsmall
  exact hs.trans (by norm_num)

private theorem abs_dist_squash_sub_dist_le_of_near_active
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) {z w : E}
    (hz : z ∈ d.finiteImage hF n) (hw : w ∈ d.finiteImage hF n)
    (hcut : d.cutoff n z ≠ 0)
    (hnear : dist z w < (2 * (1 / 1000 : ℝ) ^ n) / 100) :
    |dist (d.squash hF n z) (d.squash hF n w) - dist z w| ≤
      16 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2 * dist z w := by
  classical
  let t := 2 * (1 / 1000 : ℝ) ^ n
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨b, hb, hwb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ b ∈ d.centers n, d.weight n b z) ≠ 0 by rwa [d.sum_weight])
  have hzb : dist z b ≤ 4 * (t / 1000) :=
    d.weight_support n b hb (subset_tsupport (d.weight n b) hwb)
  have hwbDist : dist w b < t / 50 := by
    have h := dist_triangle w z b
    rw [dist_comm w z] at h
    change dist z w < t / 100 at hnear
    linarith
  have hzbDist : dist z b < t / 50 := by linarith
  have hcb : c b ≤ t := (d.center_mem n b hb).2
  have hbase : b ∈ ball (0 : E) 1 := (d.center_mem n b hb).1
  have hlocal := d.abs_dist_squash_sub_dist_le_coherence_sq hF hsmall n hbase hcb
    ⟨hz, mem_ball.mpr hzbDist⟩ ⟨hw, mem_ball.mpr hwbDist⟩
  let e := (coherenceError (ball 0 1) c L b (2 * t) ((10 : ℝ) ^ 7)).toReal
  have he : e ≤ 4 * (δ : ℝ) := by
    have hh := hF.coherenceError_le (finite_transition_delta_le_quarter hsmall)
      hbase (by positivity : 0 < 2 * t) (by linarith : c b ≤ 2 * t)
      (by norm_num : (10 : ℝ) ≤ 10 ^ 7) (by norm_num : (10 : ℝ) ^ 7 ≤ 10 ^ 13)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    simpa only [e, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] using h
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have he2 := pow_le_pow_left₀ he0 he 2
  change |dist (d.squash hF n z) (d.squash hF n w) - dist z w| ≤
    (squashDistortionBound M₁ M₂ : ℝ) * e ^ 2 * dist z w at hlocal
  calc
    _ ≤ (squashDistortionBound M₁ M₂ : ℝ) * e ^ 2 * dist z w := hlocal
    _ ≤ (squashDistortionBound M₁ M₂ : ℝ) * (4 * (δ : ℝ)) ^ 2 * dist z w :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he2 (squashDistortionBound M₁ M₂).coe_nonneg)
        dist_nonneg
    _ = _ := by ring

/-- Global distance distortion of one actual transition on its finite image.
The coefficient is independent of the stage; nearby and far pairs use the
quadratic local error and the actual displacement, respectively. -/
theorem abs_dist_squash_sub_dist_le_global
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ)
    {z w : E} (hz : z ∈ d.finiteImage hF n) (hw : w ∈ d.finiteImage hF n) :
    |dist (d.squash hF n z) (d.squash hF n w) - dist z w| ≤
      max (200 * (graphBound M₁ M₂ : ℝ) * δ)
        (16 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2) * dist z w := by
  let t := 2 * (1 / 1000 : ℝ) ^ n
  by_cases hfar : t / 100 ≤ dist z w
  · have hzmove := d.finiteImage_dist_squash_le hF hsmall n z hz
    have hwmove := d.finiteImage_dist_squash_le hF hsmall n w hw
    simp only [NNReal.coe_mul] at hzmove hwmove
    change dist (d.squash hF n z) z ≤ (graphBound M₁ M₂ : ℝ) * δ * t at hzmove
    change dist (d.squash hF n w) w ≤ (graphBound M₁ M₂ : ℝ) * δ * t at hwmove
    have hupper := dist_triangle4 (d.squash hF n z) z w (d.squash hF n w)
    rw [dist_comm w (d.squash hF n w)] at hupper
    have hlower := dist_triangle4 z (d.squash hF n z) (d.squash hF n w) w
    rw [dist_comm z (d.squash hF n z)] at hlower
    have hscale := mul_le_mul_of_nonneg_left hfar
      (by positivity : 0 ≤ 200 * (graphBound M₁ M₂ : ℝ) * δ)
    have hbound : |dist (d.squash hF n z) (d.squash hF n w) - dist z w| ≤
        200 * (graphBound M₁ M₂ : ℝ) * δ * dist z w := by
      apply abs_le.mpr
      constructor <;> nlinarith only [hzmove, hwmove, hupper, hlower, hscale]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · have hnear : dist z w < t / 100 := lt_of_not_ge hfar
    have hbound : |dist (d.squash hF n z) (d.squash hF n w) - dist z w| ≤
        16 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2 * dist z w := by
      by_cases hcz : d.cutoff n z = 0
      · by_cases hcw : d.cutoff n w = 0
        · rw [d.squash_eq_self_of_cutoff_eq_zero hF n hcz,
            d.squash_eq_self_of_cutoff_eq_zero hF n hcw, sub_self, abs_zero]
          positivity
        · have h := d.abs_dist_squash_sub_dist_le_of_near_active hF hsmall n
            hw hz hcw (by rwa [dist_comm])
          simpa only [dist_comm] using h
      · exact d.abs_dist_squash_sub_dist_le_of_near_active hF hsmall n hz hw hcz hnear
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

private theorem lipschitzOnWith_squash_of_graph_and_quadratic_budget
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1) (n : ℕ) :
    LipschitzOnWith 2 (d.squash hF n) (d.finiteImage hF n) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  have hs : (graphBound M₁ M₂ : ℝ) * δ ≤ 1 / 100000 := by exact_mod_cast hsmall
  have hq : 32 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2 ≤ 1 := by
    exact_mod_cast hquad
  have hcoeff : max (200 * (graphBound M₁ M₂ : ℝ) * δ)
      (16 * (squashDistortionBound M₁ M₂ : ℝ) * (δ : ℝ) ^ 2) ≤ 1 := by
    apply max_le <;> nlinarith only [hs, hq]
  have h := (le_abs_self _).trans (d.abs_dist_squash_sub_dist_le_global hF hsmall n hz hw)
  have hm := mul_le_mul_of_nonneg_right hcoeff (dist_nonneg (x := z) (y := w))
  change dist (d.squash hF n z) (d.squash hF n w) ≤ 2 * dist z w
  linarith

/-- The existing two-transition stopping budget makes each actual transition
2-Lipschitz on the whole actual finite image, including inactive points. -/
theorem lipschitzOnWith_squash_finiteImage_of_stopping_budget
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      B₂ * δ ≤ 1 / 100000) (n : ℕ) :
    LipschitzOnWith 2 (d.squash hF n) (d.finiteImage hF n) := by
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ δ from zero_le)).trans hreg
  exact d.lipschitzOnWith_squash_of_graph_and_quadratic_budget hF hsmall
    (quadratic_budget_of_stopping_graph_bound M₁ M₂ δ hreg) n

variable [MeasurableSpace E] [BorelSpace E]

/-- One-step spherical mass transfer between the actual successive images.
The source ball has radius twice the target radius and is centered at the
actual preimage point. No finite mass or uniform stage estimate is assumed. -/
theorem sphericalHausdorffMeasure_finiteImage_succ_inter_ball_le
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      B₂ * δ ≤ 1 / 100000)
    (n : ℕ) {x : E} (hx : x ∈ d.finiteImage hF n) (r : ℝ) :
    (Measure.sphericalHausdorffMeasure k : Measure E)
        (d.finiteImage hF (n + 1) ∩ ball (d.squash hF n x) r) ≤
      (4 : ℝ≥0∞) ^ k * (Measure.sphericalHausdorffMeasure k : Measure E)
        (d.finiteImage hF n ∩ ball x (2 * r)) := by
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ δ from zero_le)).trans hreg
  let U := d.finiteImage hF n ∩ ball x (2 * r)
  have hsub : d.finiteImage hF (n + 1) ∩ ball (d.squash hF n x) r ⊆
      d.squash hF n '' U := by
    rintro y ⟨hy, hyball⟩
    rw [d.finiteImage_succ hF n] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨z, ⟨hz, mem_ball.mpr ?_⟩, rfl⟩
    exact (d.dist_le_two_mul_dist_squash hF hsmall n hz hx).trans_lt
      (mul_lt_mul_of_pos_left (mem_ball.mp hyball) (by norm_num : (0 : ℝ) < 2))
  have hLip : LipschitzOnWith 2 (d.squash hF n) U :=
    (d.lipschitzOnWith_squash_finiteImage_of_stopping_budget hF hreg n).mono
      inter_subset_left
  have hraw := hLip.hausdorffMeasure_image_le (d := (k : ℝ)) (Nat.cast_nonneg k)
  have htwo : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
  have hcompare := Measure.hausdorffMeasure_le_two_pow_sphericalHausdorffMeasure
    (X := E) k U
  simp only [Measure.smul_apply, smul_eq_mul] at hcompare
  calc
    _ ≤ (Measure.hausdorffMeasure (k : ℝ) : Measure E)
        (d.finiteImage hF (n + 1) ∩ ball (d.squash hF n x) r) :=
      Measure.sphericalHausdorffMeasure_le_hausdorffMeasure k _
    _ ≤ (Measure.hausdorffMeasure (k : ℝ) : Measure E) (d.squash hF n '' U) :=
      measure_mono hsub
    _ ≤ (2 : ℝ≥0∞) ^ k * (Measure.hausdorffMeasure (k : ℝ) : Measure E) U := by
      simpa only [htwo, ENNReal.rpow_natCast] using hraw
    _ ≤ (2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ k *
        (Measure.sphericalHausdorffMeasure k : Measure E) U) :=
      mul_le_mul_right hcompare _
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num [U]

end Reifenberg.CutoffData
end

/-!
# One actual transition of an interior mass bound

The old local growth bound is an explicit input for
one stage. The actual displacement and a shrinking collar make its radius-2
preimage ball admissible. No uniform iteration or analytic improvement is
asserted, and no independent preimage or comparison carrier is supplied.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- An interior growth bound transfers once to the next actual finite image.
Only the actual center displacement consumes the outer collar. -/
theorem sphericalHausdorffMeasure_finiteImage_succ_inter_ball_le_of_interior_growth
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      B₂ * δ ≤ 1 / 100000)
    (n : ℕ) {b b' : ℝ} (C : ℝ≥0∞)
    (hcollar : b' + ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) *
      (2 * (1 / 1000 : ℝ) ^ n) ≤ b)
    (hgrowth : ∀ x ∈ d.finiteImage hF n, ∀ t : ℝ, 0 < t →
      4 * t ≤ b - ‖x‖ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (d.finiteImage hF n ∩ ball x t) ≤ C * ENNReal.ofReal (t ^ k))
    {y : E} (hy : y ∈ d.finiteImage hF (n + 1)) {r : ℝ} (hr : 0 < r)
    (hinside : 8 * r ≤ b' - ‖y‖) :
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (d.finiteImage hF (n + 1) ∩ ball y r) ≤
        (8 : ℝ≥0∞) ^ k * C * ENNReal.ofReal (r ^ k) := by
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ δ from zero_le)).trans hreg
  rw [d.finiteImage_succ hF n] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hmove := d.finiteImage_dist_squash_le hF hsmall n x hx
  have hnorm : ‖x‖ ≤ dist (d.squash hF n x) x + ‖d.squash hF n x‖ := by
    simpa only [dist_zero_right, dist_zero_left, dist_comm] using
      dist_triangle x (d.squash hF n x) 0
  have hmargin : 4 * (2 * r) ≤ b - ‖x‖ := by
    linarith only [hmove, hnorm, hcollar, hinside]
  have hold := hgrowth x hx (2 * r) (by positivity) hmargin
  have hscale : ENNReal.ofReal ((2 * r) ^ k) =
      (2 : ℝ≥0∞) ^ k * ENNReal.ofReal (r ^ k) := by
    rw [mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ k),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  calc
    _ ≤ (4 : ℝ≥0∞) ^ k * (Measure.sphericalHausdorffMeasure k : Measure E)
        (d.finiteImage hF n ∩ ball x (2 * r)) :=
      d.sphericalHausdorffMeasure_finiteImage_succ_inter_ball_le hF hreg n hx r
    _ ≤ (4 : ℝ≥0∞) ^ k * (C * ENNReal.ofReal ((2 * r) ^ k)) :=
      mul_le_mul' le_rfl hold
    _ = ((4 : ℝ≥0∞) * 2) ^ k * C * ENNReal.ofReal (r ^ k) := by
      rw [hscale, mul_pow]
      ac_rfl
    _ = _ := by norm_num

end Reifenberg.CutoffData
end
