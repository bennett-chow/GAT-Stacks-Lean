/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.CutoffTruncation
import HarmonicMaps.Geometry.Reifenberg.LimitLowerMass
import HarmonicMaps.Topology.MetricSpace.SeparatedCover

import HarmonicMaps.MeasureTheory.SphericalHausdorff
import HarmonicMaps.MeasureTheory.LocalMass

/-!
# Conditional rough mass of the actual limit from uniform finite-image mass

No measure semicontinuity is used. Canonical prefix lower mass and actual
common-seed trajectories turn
finite separated sets in the limit into disjoint finite-image balls. Literal
spherical covers then give the rough factor3200^k. The uniform stage upper
bound is an explicit hypothesis; harmonic restoration is not claimed here.
The center-window estimate retains
all original public contracts as exact-type specializations.
Source: working revision2026-10-26-v98, Chapter6,
`l:reifenberg:rough_limit_mass`.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
  (hreg :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    B₂ * δ ≤ 1 / 100000)
  (P : AffineSubspace ℝ E)
  (hconstant : ∀ s : ℝ, 1 ≤ s → s < 2 → L 0 s = P)

include hreg P hconstant

/-- The same canonical truncation gives all-positive-radius lower mass on
every actual finite image from stage two onward, with unchanged budgets. -/
theorem pow_le_sphericalHausdorffMeasure_finiteImage_inter_ball_of_constant_coarse
    (n : ℕ) (hn : 2 ≤ n) {x : E}
    (hx : x ∈ ball (0 : E) 1) (hximage : x ∈ D.finiteImage hF n)
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    ENNReal.ofReal (r / 200) ^ k ≤
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (D.finiteImage hF n ∩ ball x r) := by
  have hN : 0 < n - 1 := by omega
  have hn' : n - 1 + 1 = n := by omega
  have hp : (1 / 1000 : ℝ) ^ (n - 1) < 1 := by
    simpa only [pow_zero] using pow_lt_pow_right_of_lt_one₀
      (by norm_num : (0 : ℝ) < 1 / 1000)
      (by norm_num : (1 / 1000 : ℝ) < 1) hN
  have hseed := hF.seed_eq_max_cutoff_of_constant_coarse
    (ρ := 2 * (1 / 1000 : ℝ) ^ (n - 1)) (by positivity) (by linarith) P hconstant
  have hid := D.range_limitMap_truncate_eq_finiteImage hF (n - 1) hN hseed
  rw [hn'] at hid
  have hxrange : x ∈ range ((D.truncate (n - 1)).limitMap
      (hF.max_stage_cutoff (n - 1) hN)) := by
    rw [hid]
    exact hximage
  have hm := pow_le_sphericalHausdorffMeasure_limitMap_inter_ball_of_stopping_budget
    (D.truncate (n - 1)) (hF.max_stage_cutoff (n - 1) hN) hx hxrange hr hr2 hreg
  rw [hid] at hm
  exact hm

section OuterCenterWindow

variable (b : ℝ) (hb : b ≤ 13 / 16)
variable (U : ℝ≥0) {r₀ : ℝ}
  (hupper : ∀ n : ℕ, 2 ≤ n → ∀ x ∈ D.finiteImage hF n,
    x ∈ ball (0 : E) b → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (D.finiteImage hF n ∩ ball x r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)

include hb hupper

private theorem finite_limit_separated_cover_cost_le
    {x : E} (hx : x ∈ ball (0 : E) b) (hxrange : x ∈ range (D.limitMap hF))
    {R : ℝ} (hR : 0 < R) (hR₀ : 2 * R ≤ r₀) (hR8 : R ≤ 1 / 8)
    {η : ℝ} (hη : 0 < η) (hηR : η ≤ R) (J : Finset E)
    (hJ : ∀ y ∈ J, y ∈ range (D.limitMap hF) ∩ ball x R)
    (hsep : ∀ y ∈ J, ∀ z ∈ J, y ≠ z → η ≤ dist y z) :
    (J.card : ℝ≥0∞) * ENNReal.ofReal (2 * η) ^ k ≤
      (U : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k := by
  classical
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ δ from zero_le)).trans hreg
  obtain ⟨a₀, ha₀⟩ := hxrange
  choose a ha using fun y : J => (hJ y y.property).1
  have hxnorm : ‖x‖ < b := by
    simpa only [mem_ball, dist_zero_right] using hx
  let ε : ℝ := min (η / 8) ((b - ‖x‖) / 2)
  have hε : 0 < ε := lt_min (by positivity) (by linarith)
  have hnear := (Metric.tendstoUniformly_iff.mp
    (D.tendstoUniformly_finiteMap_limitMap hF hsmall)) ε hε
  obtain ⟨n, hn, hnnear⟩ := ((eventually_ge_atTop (2 : ℕ)).and hnear).exists
  have hnear' (b : L 0 ((c 0 + 2) / 2)) :
      dist (D.finiteMap hF n b) (D.limitMap hF b) < ε := by
    simpa only [dist_comm] using hnnear b
  let xₙ := D.finiteMap hF n a₀
  let yₙ : J → E := fun y => D.finiteMap hF n (a y)
  have hxdist : dist xₙ x < ε := by simpa only [ha₀] using hnear' a₀
  have hydist (y : J) : dist (yₙ y) y < ε := by
    simpa only [ha y] using hnear' (a y)
  have hxmem : xₙ ∈ D.finiteImage hF n := mem_image_of_mem _ a₀.property
  have hymem (y : J) : yₙ y ∈ D.finiteImage hF n :=
    mem_image_of_mem _ (a y).property
  have hεη : ε ≤ η / 8 := min_le_left _ _
  have hεx : ε ≤ (b - ‖x‖) / 2 := min_le_right _ _
  have hxwindow : xₙ ∈ ball (0 : E) b := by
    have ht := dist_triangle xₙ x 0
    rw [dist_zero_right, dist_zero_right] at ht
    rw [mem_ball, dist_zero_right]
    linarith only [ht, hxdist, hεx, hxnorm]
  have hyone (y : J) : yₙ y ∈ ball (0 : E) 1 := by
    have hyR : dist (y : E) x < R := (hJ y y.property).2
    have ht₁ := dist_triangle (yₙ y) y x
    have ht₂ := dist_triangle (yₙ y) x 0
    have hyε := hydist y
    rw [dist_zero_right, dist_zero_right] at ht₂
    rw [mem_ball, dist_zero_right]
    linarith only [ht₁, ht₂, hyR, hyε, hεη, hηR, hR8, hxnorm, hb]
  have hysep {y z : J} (hyz : y ≠ z) : 3 * η / 4 < dist (yₙ y) (yₙ z) := by
    have hne : (y : E) ≠ (z : E) := fun h => hyz (Subtype.ext h)
    have hs := hsep y y.property z z.property hne
    have ht₁ := dist_triangle (y : E) (yₙ y) (z : E)
    have ht₂ := dist_triangle (yₙ y) (yₙ z) (z : E)
    have hyε := hydist y
    have hzε := hydist z
    rw [dist_comm (y : E) (yₙ y)] at ht₁
    linarith only [hs, ht₁, ht₂, hyε, hzε, hεη]
  let V : J → Set E := fun y => D.finiteImage hF n ∩ ball (yₙ y) (η / 4)
  have hdisj : Pairwise (fun y z => Disjoint (V y) (V z)) := by
    intro y z hyz
    apply Disjoint.mono inter_subset_right inter_subset_right
    apply ball_disjoint_ball
    have hh := hysep hyz
    linarith
  have hmeas (y : J) : MeasurableSet (V y) :=
    (D.finiteImage_isClosed hF n).measurableSet.inter measurableSet_ball
  have houter : (⋃ y : J, V y) ⊆ D.finiteImage hF n ∩ ball xₙ (2 * R) := by
    refine iUnion_subset fun y z hz => ⟨hz.1, ?_⟩
    have hzy : dist z (yₙ y) < η / 4 := hz.2
    have hyR : dist (y : E) x < R := (hJ y y.property).2
    have ht₁ := dist_triangle z (yₙ y) (y : E)
    have ht₂ := dist_triangle z (y : E) x
    have ht₃ := dist_triangle z x xₙ
    have hyε := hydist y
    have hxε : dist x xₙ < ε := by simpa only [dist_comm] using hxdist
    change dist z xₙ < 2 * R
    linarith only [hzy, hyR, ht₁, ht₂, ht₃, hyε, hxε, hεη, hηR, hR]
  have hlower (y : J) : ENNReal.ofReal (η / 800) ^ k ≤
      (Measure.sphericalHausdorffMeasure k : Measure E) (V y) := by
    have hh := D.pow_le_sphericalHausdorffMeasure_finiteImage_inter_ball_of_constant_coarse
      hF hreg P hconstant n hn (hyone y) (hymem y)
      (by positivity : 0 < η / 4) (by linarith : η / 4 ≤ 2)
    simpa only [show η / 4 / 200 = η / 800 by ring] using hh
  have hpack : (J.card : ℝ≥0∞) * ENNReal.ofReal (η / 800) ^ k ≤
      (U : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ k := by
    calc
      _ = ∑ y : J, ENNReal.ofReal (η / 800) ^ k := by simp
      _ ≤ ∑ y : J, (Measure.sphericalHausdorffMeasure k : Measure E) (V y) :=
        Finset.sum_le_sum fun y _ => hlower y
      _ = (Measure.sphericalHausdorffMeasure k : Measure E) (⋃ y : J, V y) := by
        rw [measure_iUnion hdisj hmeas, tsum_fintype]
      _ ≤ (Measure.sphericalHausdorffMeasure k : Measure E)
          (D.finiteImage hF n ∩ ball xₙ (2 * R)) := measure_mono houter
      _ ≤ _ := hupper n hn xₙ hxmem hxwindow (2 * R) (by positivity) hR₀
  have hηscale : ENNReal.ofReal (2 * η) = ENNReal.ofReal (η / 800) * 1600 := by
    calc
      _ = ENNReal.ofReal ((η / 800) * 1600) := congrArg ENNReal.ofReal (by ring)
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; norm_num
  have hRscale : ENNReal.ofReal (3200 * R) = ENNReal.ofReal (2 * R) * 1600 := by
    calc
      _ = ENNReal.ofReal ((2 * R) * 1600) := congrArg ENNReal.ofReal (by ring)
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; norm_num
  rw [hηscale, hRscale, mul_pow, mul_pow]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_right hpack ((1600 : ℝ≥0∞) ^ k)

/-- Uniform small-radius upper mass on the actual finite images implies
rough local upper mass on their same-seed limit in the same center window.
The window bound retains every finite sample center in the original unit ball.
No measure semicontinuity or harmonic upper bound is asserted. -/
theorem sphericalHausdorffMeasure_limitMap_inter_ball_le_of_uniform_finiteImage_mass_in_outer_ball
    {x : E} (hx : x ∈ ball (0 : E) b) (hxrange : x ∈ range (D.limitMap hF))
    {R : ℝ} (hR : 0 < R) (hR₀ : 2 * R ≤ r₀) (hR8 : R ≤ 1 / 8) :
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (D.limitMap hF) ∩ ball x R) ≤
        (U : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k := by
  classical
  rw [Measure.sphericalHausdorffMeasure_apply]
  refine iSup_le fun h => iSup_le fun hh => ?_
  let η : ℝ := min R (h / 2)
  have hη : 0 < η := lt_min hR (by positivity)
  have hηR : η ≤ R := min_le_left _ _
  have hηh : 2 * η ≤ h := by have hh' := min_le_right R (h / 2); linarith
  let ε : ℝ≥0 := ⟨η, hη.le⟩
  have htotal : TotallyBounded (range (D.limitMap hF) ∩ ball x R) :=
    TotallyBounded.subset (inter_subset_right.trans ball_subset_closedBall)
      (isCompact_closedBall x R).totallyBounded
  obtain ⟨C, hCsub, hC, hCsep, hcover⟩ :=
    Metric.exists_finite_separated_cover_of_totallyBounded
      (ε := ε) (show 0 < ε from hη) htotal
  let J : Finset E := hC.toFinset
  have hJ : ∀ y ∈ J, y ∈ range (D.limitMap hF) ∩ ball x R :=
    fun y hy => hCsub (hC.mem_toFinset.mp hy)
  have hsep : ∀ y ∈ J, ∀ z ∈ J, y ≠ z → η ≤ dist y z := by
    intro y hy z hz hyz
    have hs := hCsep (hC.mem_toFinset.mp hy) (hC.mem_toFinset.mp hz) hyz
    change (ε : ℝ≥0∞) < edist y z at hs
    rw [edist_nndist] at hs
    exact (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hs)).le
  have hballs : range (D.limitMap hF) ∩ ball x R ⊆
      ⋃ y : J, ball (y : E) (2 * η) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := hcover hz
    have hd : dist z y ≤ η := by
      change edist z y ≤ (ε : ℝ≥0∞) at hzy
      rw [edist_nndist] at hzy
      exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hzy)
    refine mem_iUnion.mpr ⟨⟨y, hC.mem_toFinset.mpr hy⟩, ?_⟩
    change dist z y < 2 * η
    linarith only [hd, hη]
  calc
    Measure.sphericalHausdorffContent k h (range (D.limitMap hF) ∩ ball x R) ≤
        ∑' _y : J, ENNReal.ofReal (2 * η) ^ k :=
      Measure.sphericalHausdorffContent_le_tsum_of_ball_cover k h _
        (fun y : J => (y : E)) (fun _ => 2 * η) (fun _ => by positivity)
        (fun _ => hηh) hballs
    _ = (J.card : ℝ≥0∞) * ENNReal.ofReal (2 * η) ^ k := by
      rw [tsum_fintype]
      simp
    _ ≤ _ := D.finite_limit_separated_cover_cost_le hF hreg P hconstant b hb U hupper
      hx hxrange hR hR₀ hR8 hη hηR J hJ hsep


end OuterCenterWindow

section CenterWindow

variable (b : ℝ) (hb : b ≤ 3 / 4)
variable (U : ℝ≥0) {r₀ : ℝ}
  (hupper : ∀ n : ℕ, 2 ≤ n → ∀ x ∈ D.finiteImage hF n,
    x ∈ ball (0 : E) b → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (D.finiteImage hF n ∩ ball x r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)

include hb hupper

/-- The original three-quarter center-window interface is the unchanged
restriction of the larger-window same-seed mass passage. -/
theorem sphericalHausdorffMeasure_limitMap_inter_ball_le_of_uniform_finiteImage_mass_in_ball
    {x : E} (hx : x ∈ ball (0 : E) b) (hxrange : x ∈ range (D.limitMap hF))
    {R : ℝ} (hR : 0 < R) (hR₀ : 2 * R ≤ r₀) (hR8 : R ≤ 1 / 8) :
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (D.limitMap hF) ∩ ball x R) ≤
        (U : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k := by
  exact D.sphericalHausdorffMeasure_limitMap_inter_ball_le_of_uniform_finiteImage_mass_in_outer_ball
    hF hreg P hconstant b (hb.trans (by norm_num)) U hupper hx hxrange hR hR₀ hR8

end CenterWindow

variable (U : ℝ≥0) {r₀ : ℝ}
  (hupper : ∀ n : ℕ, 2 ≤ n → ∀ x ∈ D.finiteImage hF n,
    x ∈ ball (0 : E) (1 / 2) → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (D.finiteImage hF n ∩ ball x r) ≤ (U : ℝ≥0∞) * ENNReal.ofReal r ^ k)

include hupper

/-- The original half-ball endpoint is the exact specialization of the
shared center-window proof. -/
theorem sphericalHausdorffMeasure_limitMap_inter_ball_le_of_uniform_finiteImage_mass
    {x : E} (hx : x ∈ ball (0 : E) (1 / 2)) (hxrange : x ∈ range (D.limitMap hF))
    {R : ℝ} (hR : 0 < R) (hR₀ : 2 * R ≤ r₀) (hR8 : R ≤ 1 / 8) :
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (D.limitMap hF) ∩ ball x R) ≤
        (U : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k := by
  exact D.sphericalHausdorffMeasure_limitMap_inter_ball_le_of_uniform_finiteImage_mass_in_ball
    hF hreg P hconstant (1 / 2) (by norm_num) U hupper hx hxrange hR hR₀ hR8

end Reifenberg.CutoffData
end

/-!
## Finite mass of the actual half-ball image

Uniform finite-stage local growth gives a finite measure on the same actual
half-ball image by the rough limit bound and a finite internal cover.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform finite-image upper mass gives finite spherical mass of the SAME
actual limit in the half ball. The local radius is strictly positive and the
finite-stage hypothesis is the one used by the direct finite-to-limit theorem. -/
theorem isFiniteMeasure_limitMap_inter_halfBall_of_uniform_finiteImage_mass
    {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
    {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
    (hF : IsReifenbergSubspaceFamily k δ c L)
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * δ ≤ 1 / 100000)
    (P : AffineSubspace ℝ E)
    (hconstant : ∀ s : ℝ, 1 ≤ s → s < 2 → L 0 s = P)
    (U : ℝ≥0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hupper : ∀ n : ℕ, 2 ≤ n → ∀ x ∈ D.finiteImage hF n,
      x ∈ ball (0 : E) (1 / 2) → ∀ r : ℝ, 0 < r → r ≤ r₀ →
        (Measure.sphericalHausdorffMeasure k : Measure E)
          (D.finiteImage hF n ∩ ball x r) ≤
            (U : ℝ≥0∞) * ENNReal.ofReal r ^ k) :
    IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k : Measure E).restrict
      (range (D.limitMap hF) ∩ ball (0 : E) (1 / 2))) := by
  let K := range (D.limitMap hF)
  let μ := (Measure.sphericalHausdorffMeasure k : Measure E).restrict K
  let r : ℝ := min (r₀ / 2) (1 / 8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrr₀ : 2 * r ≤ r₀ := by
    have hh : r ≤ r₀ / 2 := min_le_left _ _
    linarith only [hh]
  have hr8 : r ≤ 1 / 8 := min_le_right _ _
  have hball : ∀ x ∈ K ∩ ball (0 : E) (1 / 2), μ (ball x r) ≤
      (U : ℝ≥0∞) * ENNReal.ofReal (3200 * r) ^ k := by
    intro x hx
    have hh := D.sphericalHausdorffMeasure_limitMap_inter_ball_le_of_uniform_finiteImage_mass
      hF hreg P hconstant U hupper hx.2 hx.1 hr hrr₀ hr8
    change (Measure.sphericalHausdorffMeasure k : Measure E).restrict K (ball x r) ≤ _
    rw [Measure.restrict_apply measurableSet_ball]
    simpa only [K, inter_comm] using hh
  have hcover := MeasureTheory.measure_inter_ball_le_of_internal_ball_bound
    μ K (0 : E) (by norm_num : (0 : ℝ) ≤ 1 / 2) hr
    ((U : ℝ≥0∞) * ENNReal.ofReal (3200 * r) ^ k) hball
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ δ from zero_le)).trans hreg
  have hK : IsClosed K := (D.limitMap_isClosedEmbedding hF hsmall).isClosed_range
  have hmeas : MeasurableSet (K ∩ ball (0 : E) (1 / 2)) :=
    hK.measurableSet.inter measurableSet_ball
  have hrestrict : μ (K ∩ ball (0 : E) (1 / 2)) =
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (K ∩ ball (0 : E) (1 / 2)) := by
    rw [Measure.restrict_apply hmeas]
    congr 1
    exact inter_eq_left.mpr inter_subset_left
  have hfinite : (Measure.sphericalHausdorffMeasure k : Measure E)
      (K ∩ ball (0 : E) (1 / 2)) < ∞ := by
    rw [← hrestrict]
    exact hcover.trans_lt (by finiteness)
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact hfinite

end Reifenberg.CutoffData
end
