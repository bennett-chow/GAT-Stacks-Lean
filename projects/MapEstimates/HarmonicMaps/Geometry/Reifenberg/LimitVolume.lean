/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LocalDiniMass
import HarmonicMaps.Geometry.Reifenberg.SharpLimitLowerMass
import HarmonicMaps.Analysis.SpecialFunctions.ExpInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Two-sided local volume of the actual stopped image

Sharp centered Dini levels and a direct Markov split give the near-Euclidean
upper coefficient. Finite actual integrated coherence is normalized only after
its finiteness is known. The lower endpoint is the same actual carrier's
projection-coverage bound. One dimensional choice of cutoff budgets, volume
constant and positive tolerance precedes every cutoff, data witness and family.
The canonical measure is the Euclidean rank-k unit-ball weight times spherical
measure. Rank zero is included; the exponential quotient requires positive
error and radius. No annular coherence or packing input is supplied here.
Source: Chow--Jiang--Naber, working revision2026-10-26-v74, Chapter6,
`c:reifenberg:actual_near_euclidean_upper_mass` and
`c:Reifenberg_subspace_volume`.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Actual integrated local coherence controls the weighted mass in a ball
centered on the same limit range. The positive error parameter sets the Markov
threshold. Both zero weight and zero integrated-error bound are allowed; the
carrier need not be assumed measurable or of finite mass. -/
theorem smul_sphericalHausdorffMeasure_limitMap_inter_ball_le_sharp_of_integrated_coherence_le
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      B₂ * δ ≤ 1 / 100000)
    (hδpos : 0 < δ)
    {x : E} (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1)
    (ω A : ℝ≥0)
    (hJ : (∫⁻ y in range (d.limitMap hF) ∩ ball x r,
      ∫⁻ s in Icc (c y) (2 * r),
        coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
        ∂((ω : ℝ≥0∞) • (Measure.sphericalHausdorffMeasure k : Measure E))) ≤
      (A : ℝ≥0∞) * ENNReal.ofReal r ^ k) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    let Γ : ℝ≥0 := 1 + 200 * B₂ * δ
    let C₀ := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
      128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
    let C₁ := (C₀ + 4096 * (squashDistortionBound M₁ M₂ : ℝ)) *
      (1 + 16 * Real.log 100)
    let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C₁ * (2 * (δ : ℝ) + A / δ)))
    ((ω : ℝ≥0∞) • (Measure.sphericalHausdorffMeasure k : Measure E))
      (range (d.limitMap hF) ∩ ball x r) ≤
      ((ω : ℝ≥0∞) * (Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) + δ) *
        ENNReal.ofReal r ^ k := by
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  let Γ : ℝ≥0 := 1 + 200 * B₂ * δ
  let C₀ := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
    128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  let C₁ := (C₀ + 4096 * (squashDistortionBound M₁ M₂ : ℝ)) *
    (1 + 16 * Real.log 100)
  let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C₁ * (2 * (δ : ℝ) + A / δ)))
  let μ : Measure E := (ω : ℝ≥0∞) • Measure.sphericalHausdorffMeasure k
  let T := range (d.limitMap hF) ∩ ball x r
  let I : E → ℝ≥0∞ := fun y => ∫⁻ s in Icc (c y) (2 * r),
    coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  let J := ∫⁻ y in T, I y ∂μ
  let b : ℝ≥0 := δ + A / δ
  change μ T ≤ ((ω : ℝ≥0∞) * (Γ : ℝ≥0∞) ^ k *
    (Λ : ℝ≥0∞) ^ (2 * k) + δ) * ENNReal.ofReal r ^ k
  have hb : 0 < b :=
    hδpos.trans_le (show δ ≤ δ + A / δ from le_add_of_nonneg_right zero_le)
  have hbzero : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hb.ne'
  have hparam : (δ : ℝ) + b = 2 * (δ : ℝ) + A / δ := by
    simp only [b, NNReal.coe_add, NNReal.coe_div]
    ring
  have hAb : A ≤ δ * b := by
    calc
      A = δ * (A / δ) := (mul_div_cancel₀ A hδpos.ne').symm
      _ ≤ δ * (δ + A / δ) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (show 0 ≤ δ from zero_le)) (show 0 ≤ δ from zero_le)
      _ = δ * b := rfl
  have hAbE : (A : ℝ≥0∞) ≤ (δ : ℝ≥0∞) * b := by
    simpa only [ENNReal.coe_mul] using ENNReal.coe_le_coe.mpr hAb
  have hbad : J / (b : ℝ≥0∞) ≤ (δ : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
    apply (ENNReal.div_le_iff hbzero ENNReal.coe_ne_top).mpr
    calc
      J ≤ (A : ℝ≥0∞) * ENNReal.ofReal r ^ k := hJ
      _ ≤ ((δ : ℝ≥0∞) * b) * ENNReal.ofReal r ^ k := mul_le_mul' hAbE le_rfl
      _ = ((δ : ℝ≥0∞) * ENNReal.ofReal r ^ k) * b := by ring
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show 0 ≤ δ from zero_le)).trans hreg
  have hδ : (δ : ℝ) ≤ 1 / 4 := by
    have hG : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
      unfold graphBound
      calc
        1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
        _ ≤ _ := le_add_of_nonneg_right zero_le
    have hd : δ ≤ graphBound M₁ M₂ * δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hG (show 0 ≤ δ from zero_le)
    have hsR : (δ : ℝ) ≤ 1 / 100000 := by exact_mod_cast hd.trans hsmall
    exact hsR.trans (by norm_num)
  have hm : AEMeasurable I (μ.restrict (ball (0 : E) 1)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_ball
      (hF.measurable_lintegral_sq_coherenceError hδ
        (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 13) le_rfl)
  have hmT : AEMeasurable I (μ.restrict T) :=
    hm.mono_measure (Measure.restrict_mono_set μ
      (show T ⊆ ball (0 : E) 1 from fun _ hy => hball hy.2))
  have hlevel := d.sphericalHausdorffMeasure_limitMap_local_dini_level_le_of_mem_range
    hF hreg hxrange hr hball b
  change (Measure.sphericalHausdorffMeasure k : Measure E)
      (T ∩ {y | I y ≤ (b : ℝ≥0∞)}) ≤
    (Γ : ℝ≥0∞) ^ k *
      (Real.toNNReal (Real.exp (C₁ * ((δ : ℝ) + b))) : ℝ≥0∞) ^ (2 * k) *
        ENNReal.ofReal r ^ k at hlevel
  rw [hparam] at hlevel
  have hgood : μ (T ∩ {y | I y ≤ (b : ℝ≥0∞)}) ≤
      (ω : ℝ≥0∞) * ((Γ : ℝ≥0∞) ^ k *
        (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k) := by
    change ((ω : ℝ≥0∞) • (Measure.sphericalHausdorffMeasure k : Measure E))
      (T ∩ {y | I y ≤ (b : ℝ≥0∞)}) ≤ _
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right hlevel _
  have hmarkov := MeasureTheory.measure_le_sublevel_add_setLIntegral_div μ T hmT
    hbzero (ENNReal.coe_ne_top (r := b))
  calc
    μ T ≤ μ (T ∩ {y | I y ≤ (b : ℝ≥0∞)}) + J / (b : ℝ≥0∞) := hmarkov
    _ ≤ (ω : ℝ≥0∞) * ((Γ : ℝ≥0∞) ^ k *
        (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k) +
          (δ : ℝ≥0∞) * ENNReal.ofReal r ^ k := add_le_add hgood hbad
    _ = ((ω : ℝ≥0∞) * (Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) + δ) *
        ENNReal.ofReal r ^ k := by ring

end Reifenberg.CutoffData
end


open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData

private theorem finite_weighted_coefficient_eq_ofReal
    (k : ℕ) (ω Γ Λ δ : ℝ≥0) :
    (ω : ℝ≥0∞) * (Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) + δ =
      ENNReal.ofReal ((ω : ℝ) * (Γ : ℝ) ^ k * (Λ : ℝ) ^ (2 * k) + δ) := by
  rw [ENNReal.ofReal_add (by positivity) δ.coe_nonneg,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ω.coe_nonneg,
    ENNReal.ofReal_pow Γ.coe_nonneg, ENNReal.ofReal_pow Λ.coe_nonneg]
  simp only [ENNReal.ofReal_coe_nnreal]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {L : E → ℝ → AffineSubspace ℝ E}

/-- A finite bound on the actual weighted local coherence integral yields
the near-Euclidean upper-mass shape on the same limit carrier. The explicit
constant K is fixed before δ and A. Positive weight and positive δ are
required only for the stated factorization; the integrated-error bound A
may be zero. The stopping budget itself supplies δ≤1. -/
theorem smul_sphericalHausdorffMeasure_limitMap_inter_ball_le_nearEuclidean
    (ω : ℝ≥0) (hω : 0 < ω) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    let D : ℝ := 200 * (B₂ : ℝ)
    let C₀ := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
      128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
    let C₁ := (C₀ + 4096 * (squashDistortionBound M₁ M₂ : ℝ)) *
      (1 + 16 * Real.log 100)
    let H := (k : ℝ) * D + 4 * k * C₁
    let K := Real.exp H - 1 + (ω : ℝ)⁻¹ + 2 * k * C₁
    ∀ {δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k δ c L),
      B₂ * δ ≤ 1 / 100000 → 0 < δ →
      ∀ {x : E}, x ∈ range (d.limitMap hF) →
      ∀ {r : ℝ}, 0 < r → ball x r ⊆ ball (0 : E) 1 →
      ∀ A : ℝ≥0,
      (∫⁻ y in range (d.limitMap hF) ∩ ball x r,
        ∫⁻ s in Icc (c y) (2 * r),
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
          ∂((ω : ℝ≥0∞) • (Measure.sphericalHausdorffMeasure k : Measure E))) ≤
        (A : ℝ≥0∞) * ENNReal.ofReal r ^ k →
      ((ω : ℝ≥0∞) • (Measure.sphericalHausdorffMeasure k : Measure E))
        (range (d.limitMap hF) ∩ ball x r) ≤
        ENNReal.ofReal ((ω : ℝ) * (1 + K * δ) * Real.exp (K * A / δ)) *
          ENNReal.ofReal r ^ k := by
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  let D : ℝ := 200 * (B₂ : ℝ)
  let C₀ := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
    128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  let C₁ := (C₀ + 4096 * (squashDistortionBound M₁ M₂ : ℝ)) *
    (1 + 16 * Real.log 100)
  let H : ℝ := (k : ℝ) * D + 4 * k * C₁
  let K : ℝ := Real.exp H - 1 + (ω : ℝ)⁻¹ + 2 * k * C₁
  dsimp only
  intro δ hF hreg hδpos x hxrange r hr hball A hJ
  let Γ : ℝ≥0 := 1 + 200 * B₂ * δ
  let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C₁ * (2 * (δ : ℝ) + A / δ)))
  let μ : Measure E := (ω : ℝ≥0∞) • Measure.sphericalHausdorffMeasure k
  let T := range (d.limitMap hF) ∩ ball x r
  change μ T ≤ ENNReal.ofReal ((ω : ℝ) * (1 + K * δ) *
    Real.exp (K * A / δ)) * ENNReal.ofReal r ^ k
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ δ from zero_le)).trans hreg
  have hδ₁ : (δ : ℝ) ≤ 1 := by
    have hG : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
      unfold graphBound
      calc
        1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
        _ ≤ _ := le_add_of_nonneg_right zero_le
    have hd : δ ≤ graphBound M₁ M₂ * δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hG
        (show (0 : ℝ≥0) ≤ δ from zero_le)
    have hsR : (δ : ℝ) ≤ 1 / 100000 := by exact_mod_cast hd.trans hsmall
    exact hsR.trans (by norm_num)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog100 : 0 ≤ Real.log (100 : ℝ) := Real.log_nonneg (by norm_num)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hΓ : (Γ : ℝ) = 1 + D * δ := by
    simp only [Γ, D, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one,
      NNReal.coe_ofNat]
  have hΛ : (Λ : ℝ) = Real.exp (C₁ * (2 * (δ : ℝ) + A / δ)) :=
    Real.coe_toNNReal _ (Real.exp_pos _).le
  have hΛpow : (Λ : ℝ) ^ (2 * k) =
      Real.exp (2 * k * C₁ * (2 * (δ : ℝ) + A / δ)) := by
    rw [hΛ, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hscalar := Real.mul_one_add_pow_mul_exp_add_le k hD hC₁
    (show (0 : ℝ) < ω by exact_mod_cast hω)
    (show (0 : ℝ) < δ by exact_mod_cast hδpos) hδ₁ A.coe_nonneg
  change (ω : ℝ) * (1 + D * δ) ^ k *
      Real.exp (2 * k * C₁ * (2 * (δ : ℝ) + A / δ)) + δ ≤
    (ω : ℝ) * (1 + K * δ) * Real.exp (K * A / δ) at hscalar
  have hcoefficient : (ω : ℝ≥0∞) * (Γ : ℝ≥0∞) ^ k *
      (Λ : ℝ≥0∞) ^ (2 * k) + δ ≤
      ENNReal.ofReal ((ω : ℝ) * (1 + K * δ) * Real.exp (K * A / δ)) := by
    rw [finite_weighted_coefficient_eq_ofReal, hΓ, hΛpow]
    exact ENNReal.ofReal_le_ofReal hscalar
  have hmass :=
    d.smul_sphericalHausdorffMeasure_limitMap_inter_ball_le_sharp_of_integrated_coherence_le
      hF hreg hδpos hxrange hr hball ω A hJ
  change μ T ≤ ((ω : ℝ≥0∞) * (Γ : ℝ≥0∞) ^ k *
    (Λ : ℝ≥0∞) ^ (2 * k) + δ) * ENNReal.ofReal r ^ k at hmass
  exact hmass.trans (mul_le_mul' hcoefficient le_rfl)

end Reifenberg.CutoffData
end


open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData

/-- The canonical ball coefficient is positive in every rank, including zero. -/
private theorem canonical_unit_ball_weight_pos (k : ℕ) :
    0 < (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toNNReal := by
  apply ENNReal.toNNReal_pos
  · exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin k)) zero_lt_one).ne'
  · exact measure_ball_lt_top.ne

/-- Exact normalization of a finite extended integral at a positive radius. -/
private theorem finite_integral_normalized_mul_radius
    (J : ℝ≥0∞) (hJ : J ≠ ∞) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ((J.toNNReal / (Real.toNNReal r) ^ k : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal r ^ k = J := by
  let R : ℝ≥0 := Real.toNNReal r
  have hR : R ≠ 0 := (Real.toNNReal_pos.mpr hr).ne'
  change ((J.toNNReal / R ^ k : ℝ≥0) : ℝ≥0∞) * (R : ℝ≥0∞) ^ k = J
  rw [← ENNReal.coe_pow, ← ENNReal.coe_mul,
    div_mul_cancel₀ _ (pow_ne_zero k hR), ENNReal.coe_toNNReal hJ]

/-- The NNReal normalization has exactly the real value used in the book.
Its use below is guarded by finiteness of the original extended integral. -/
private theorem finite_integral_normalized_coe
    (J : ℝ≥0∞) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ((J.toNNReal / (Real.toNNReal r) ^ k : ℝ≥0) : ℝ) = J.toReal / r ^ k := by
  rw [NNReal.coe_div, NNReal.coe_pow, ENNReal.coe_toNNReal_eq_toReal,
    Real.coe_toNNReal r hr.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {L : E → ℝ → AffineSubspace ℝ E}

/-- The actual finite integrated coherence gives the canonical weighted
near-Euclidean upper bound on a ball centered on the same limit carrier.
The constant K is fixed by the cutoff budgets and rank before δ, the family,
the center and radius. The real normalization is used only after J ≠ infinity.
The inner logarithmic integral is extended, with local upper endpoint 2r;
zero cutoff and empty intervals retain their actual measure-theoretic meaning. -/
theorem smul_sphericalHausdorffMeasure_limitMap_inter_ball_le_nearEuclidean_of_lintegral_ne_top :
    let ω : ℝ≥0 := (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toNNReal
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    let D : ℝ := 200 * (B₂ : ℝ)
    let C₀ := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
      128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
    let C₁ := (C₀ + 4096 * (squashDistortionBound M₁ M₂ : ℝ)) *
      (1 + 16 * Real.log 100)
    let H := (k : ℝ) * D + 4 * k * C₁
    let K := Real.exp H - 1 + (ω : ℝ)⁻¹ + 2 * k * C₁
    ∀ {δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k δ c L),
      B₂ * δ ≤ 1 / 100000 → 0 < δ →
      ∀ {x : E}, x ∈ range (d.limitMap hF) →
      ∀ {r : ℝ}, 0 < r → ball x r ⊆ ball (0 : E) 1 →
      let μ : Measure E := (ω : ℝ≥0∞) • Measure.sphericalHausdorffMeasure k
      let T := range (d.limitMap hF) ∩ ball x r
      let J := ∫⁻ y in T,
        ∫⁻ s in Icc (c y) (2 * r),
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) ∂μ
      J ≠ ∞ →
      μ T ≤ ENNReal.ofReal ((ω : ℝ) * (1 + K * δ) *
        Real.exp (K * (J.toReal / r ^ k) / δ)) * ENNReal.ofReal r ^ k := by
  let ω : ℝ≥0 := (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toNNReal
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  let D : ℝ := 200 * (B₂ : ℝ)
  let C₀ := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
    128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  let C₁ := (C₀ + 4096 * (squashDistortionBound M₁ M₂ : ℝ)) *
    (1 + 16 * Real.log 100)
  let H : ℝ := (k : ℝ) * D + 4 * k * C₁
  let K : ℝ := Real.exp H - 1 + (ω : ℝ)⁻¹ + 2 * k * C₁
  dsimp only
  intro δ hF hreg hδpos x hxrange r hr hball
  let μ : Measure E := (ω : ℝ≥0∞) • Measure.sphericalHausdorffMeasure k
  let T := range (d.limitMap hF) ∩ ball x r
  let J : ℝ≥0∞ := ∫⁻ y in T,
    ∫⁻ s in Icc (c y) (2 * r),
      coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) ∂μ
  change J ≠ ∞ → μ T ≤ ENNReal.ofReal ((ω : ℝ) * (1 + K * δ) *
    Real.exp (K * (J.toReal / r ^ k) / δ)) * ENNReal.ofReal r ^ k
  intro hJ
  let A : ℝ≥0 := J.toNNReal / (Real.toNNReal r) ^ k
  have hω : 0 < ω := canonical_unit_ball_weight_pos k
  have hnormalize : (A : ℝ≥0∞) * ENNReal.ofReal r ^ k = J :=
    finite_integral_normalized_mul_radius J hJ hr k
  have hA : (A : ℝ) = J.toReal / r ^ k :=
    finite_integral_normalized_coe J hr k
  have hmass := d.smul_sphericalHausdorffMeasure_limitMap_inter_ball_le_nearEuclidean
    ω hω hF hreg hδpos hxrange hr hball A hnormalize.symm.le
  change μ T ≤ ENNReal.ofReal ((ω : ℝ) * (1 + K * δ) *
    Real.exp (K * A / δ)) * ENNReal.ofReal r ^ k at hmass
  rw [hA] at hmass
  exact hmass

end Reifenberg.CutoffData
end


open Set Metric MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section

namespace Reifenberg

/-- The actual admissible seed, rather than an assumed rank restriction,
bounds the family rank by the Euclidean ambient dimension. -/
private theorem family_rank_le_ambient_dimension {m k : ℕ} {δ : ℝ≥0}
    {c : EuclideanSpace ℝ (Fin m) → ℝ}
    {L : EuclideanSpace ℝ (Fin m) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin m))}
    (hF : IsReifenbergSubspaceFamily k δ c L) : k ≤ m := by
  have hseed := hF.seed_scale_properties
  have hdim := hF.dimension 0 (mem_ball_self (by norm_num)) ((c 0 + 2) / 2)
    (by linarith only [hseed.1]) hseed.2.1.le hseed.2.2.1.le
  calc
    k = Module.finrank ℝ (L 0 ((c 0 + 2) / 2)).direction := hdim.2.symm
    _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.finrank_le _
    _ = m := by simp

/-- This tolerance gives the existing stopping budget without assuming B>0. -/
private theorem stopping_budget_of_dimensional_tolerance {B δ : ℝ≥0}
    (hδ : δ ≤ 1 / (100000 * (B + 1))) : B * δ ≤ 1 / 100000 := by
  have hden : (0 : ℝ≥0) < 100000 * (B + 1) := by positivity
  have hmul : δ * (100000 * (B + 1)) ≤ 1 := (le_div_iff₀ hden).mp hδ
  have hstep : (100000 : ℝ≥0) * (B * δ) ≤ 1 := by
    calc
      100000 * (B * δ) ≤ 100000 * ((B + 1) * δ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le) zero_le)
          (by norm_num)
      _ = δ * (100000 * (B + 1)) := by ring
      _ ≤ 1 := hmul
  apply (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 100000)).mpr
  simpa only [mul_comm] using hstep

/-- Enlargement of a finite upper-volume coefficient. The smaller constant
need not be nonnegative; the enlarged prefactor is nonnegative. -/
private theorem nearEuclidean_coefficient_mono {ω K C δ A : ℝ}
    (hω : 0 ≤ ω) (hC : 0 ≤ C) (hKC : K ≤ C) (hδ : 0 < δ) (hA : 0 ≤ A) :
    ω * (1 + K * δ) * Real.exp (K * A / δ) ≤
      ω * (1 + C * δ) * Real.exp (C * A / δ) := by
  have hfront : ω * (1 + K * δ) ≤ ω * (1 + C * δ) :=
    mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right hKC hδ.le) 1) hω
  have hrate : Real.exp (K * A / δ) ≤ Real.exp (C * A / δ) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hA) hδ.le)
  calc
    _ ≤ ω * (1 + C * δ) * Real.exp (K * A / δ) :=
      mul_le_mul_of_nonneg_right hfront (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left hrate (by positivity)

/-- Uniform actual volume constants in every Euclidean ambient dimension.
Every cutoff has data with the chosen budgets, and the conclusions hold for
every such data witness. The finite-integral upper branch uses the actual
local logarithmic integral and canonical Euclidean rank-k weight. No finite
carrier mass, lower-mass premise, center Dini bound, or desired volume
conclusion is assumed. Positive δ and positive r are explicit. -/
theorem exists_dimensional_stopped_image_volume_constants (m : ℕ) :
    ∃ M₁ M₂ : ℝ≥0, ∃ C : ℝ, ∃ ε : ℝ≥0,
      0 < C ∧ 0 < ε ∧
      (∀ c : EuclideanSpace ℝ (Fin m) → ℝ, Nonempty (CutoffData c M₁ M₂)) ∧
      ∀ (c : EuclideanSpace ℝ (Fin m) → ℝ) (d : CutoffData c M₁ M₂)
        (k : ℕ) (δ : ℝ≥0)
        (L : EuclideanSpace ℝ (Fin m) → ℝ →
          AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))
        (hF : IsReifenbergSubspaceFamily k δ c L),
        0 < δ → δ ≤ ε →
        ∀ (x : EuclideanSpace ℝ (Fin m)), x ∈ range (d.limitMap hF) →
        ∀ r : ℝ, 0 < r → ball x r ⊆ ball (0 : EuclideanSpace ℝ (Fin m)) 1 →
        let ω : ℝ≥0 := (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toNNReal
        let μ : Measure (EuclideanSpace ℝ (Fin m)) :=
          (ω : ℝ≥0∞) • Measure.sphericalHausdorffMeasure k
        let T := range (d.limitMap hF) ∩ ball x r
        let J := ∫⁻ y in T,
          ∫⁻ s in Icc (c y) (2 * r),
            coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
              ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) ∂μ
        (ω : ℝ≥0∞) * ENNReal.ofReal (1 - C * δ) * ENNReal.ofReal r ^ k ≤ μ T ∧
        (J ≠ ∞ → μ T ≤ ENNReal.ofReal ((ω : ℝ) * (1 + C * δ) *
          Real.exp (C * (J.toReal / r ^ k) / δ)) * ENNReal.ofReal r ^ k) := by
  classical
  obtain ⟨M₁, M₂, hdata⟩ := exists_cutoffData (E := EuclideanSpace ℝ (Fin m))
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  let lowerC : ℝ := 1000000 * (graphBound M₁ M₂ : ℝ) + 200 * B₂
  let D : ℝ := 200 * (B₂ : ℝ)
  let C₀ := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
    128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  let C₁ := (C₀ + 4096 * (squashDistortionBound M₁ M₂ : ℝ)) *
    (1 + 16 * Real.log 100)
  let weight : ℕ → ℝ≥0 := fun i =>
    (volume (ball (0 : EuclideanSpace ℝ (Fin i)) 1)).toNNReal
  let upperK : ℕ → ℝ := fun i =>
    Real.exp ((i : ℝ) * D + 4 * i * C₁) - 1 + (weight i : ℝ)⁻¹ + 2 * i * C₁
  let S : ℝ := ∑ i ∈ Finset.range (m + 1), max (upperK i) 0
  let C : ℝ := 1 + (m : ℝ) * lowerC + S
  let ε : ℝ≥0 := 1 / (100000 * (B₂ + 1))
  have hlowerC : 0 ≤ lowerC := by dsimp only [lowerC]; positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => le_max_right (upperK i) 0
  have hmLower : 0 ≤ (m : ℝ) * lowerC := mul_nonneg (Nat.cast_nonneg m) hlowerC
  have hC : 0 < C := by dsimp only [C]; linarith
  have hε : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨M₁, M₂, C, ε, hC, hε, hdata, ?_⟩
  intro c d k δ L hF hδ hδε x hxrange r hr hball
  let ω : ℝ≥0 := weight k
  let μ : Measure (EuclideanSpace ℝ (Fin m)) :=
    (ω : ℝ≥0∞) • Measure.sphericalHausdorffMeasure k
  let T := range (d.limitMap hF) ∩ ball x r
  let J : ℝ≥0∞ := ∫⁻ y in T,
    ∫⁻ s in Icc (c y) (2 * r),
      coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) ∂μ
  change (ω : ℝ≥0∞) * ENNReal.ofReal (1 - C * δ) * ENNReal.ofReal r ^ k ≤ μ T ∧
    (J ≠ ∞ → μ T ≤ ENNReal.ofReal ((ω : ℝ) * (1 + C * δ) *
      Real.exp (C * (J.toReal / r ^ k) / δ)) * ENNReal.ofReal r ^ k)
  have hreg : B₂ * δ ≤ 1 / 100000 := stopping_budget_of_dimensional_tolerance hδε
  have hk : k ≤ m := family_rank_le_ambient_dimension hF
  have hkR : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hmC : (m : ℝ) * lowerC ≤ C := by dsimp only [C]; linarith
  have hkC : (k : ℝ) * lowerC ≤ C :=
    (mul_le_mul_of_nonneg_right hkR hlowerC).trans hmC
  have hKS : upperK k ≤ S := by
    apply (le_max_left (upperK k) 0).trans
    exact Finset.single_le_sum (fun i _ => le_max_right (upperK i) 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hSC : S ≤ C := by dsimp only [C]; linarith
  have hKC : upperK k ≤ C := hKS.trans hSC
  constructor
  · have hlower := d.smul_sphericalHausdorffMeasure_limitMap_inter_ball_ge_linear
      hF ω hxrange hr hball hreg
    change (ω : ℝ≥0∞) * ENNReal.ofReal (1 - (k : ℝ) * lowerC * δ) *
      ENNReal.ofReal r ^ k ≤ μ T at hlower
    have hfactor : ENNReal.ofReal (1 - C * δ) ≤
        ENNReal.ofReal (1 - (k : ℝ) * lowerC * δ) :=
      ENNReal.ofReal_le_ofReal
        (sub_le_sub_left (mul_le_mul_of_nonneg_right hkC δ.coe_nonneg) 1)
    exact (mul_le_mul' (mul_le_mul' le_rfl hfactor) le_rfl).trans hlower
  · intro hJ
    have hupper :=
      d.smul_sphericalHausdorffMeasure_limitMap_inter_ball_le_nearEuclidean_of_lintegral_ne_top
        hF hreg hδ hxrange hr hball hJ
    change μ T ≤ ENNReal.ofReal ((ω : ℝ) * (1 + upperK k * δ) *
      Real.exp (upperK k * (J.toReal / r ^ k) / δ)) * ENNReal.ofReal r ^ k at hupper
    have hA : 0 ≤ J.toReal / r ^ k :=
      div_nonneg ENNReal.toReal_nonneg (pow_nonneg hr.le k)
    have hscalar := nearEuclidean_coefficient_mono ω.coe_nonneg hC.le hKC
      (show (0 : ℝ) < δ by exact_mod_cast hδ) hA
    have hfactor : ENNReal.ofReal ((ω : ℝ) * (1 + upperK k * δ) *
        Real.exp (upperK k * (J.toReal / r ^ k) / δ)) ≤
        ENNReal.ofReal ((ω : ℝ) * (1 + C * δ) *
          Real.exp (C * (J.toReal / r ^ k) / δ)) :=
      ENNReal.ofReal_le_ofReal hscalar
    exact hupper.trans (mul_le_mul' hfactor le_rfl)

end Reifenberg
end

/-! Exact zero error and small-Dini near-unit volume. Source: working
revision2026-10-26-v75, Chapter6, `rm:reifenberg:zero_error_volume` and
volume part(2) of `thm: W1pRectifiableReif_subspaceapprox`. The zero branch
precedes division; the book's strict Dini premise remains unchanged. -/

noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ}
  {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k 0 c L)

/-- Exact spherical mass of an interior ball centered on the same actual
zero-error limit image. All construction budgets vanish automatically; rank
zero and zero cutoff are included. -/
theorem sphericalHausdorffMeasure_limitMap_inter_ball_eq_of_zero_error
    {x : E} (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1) :
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (d.limitMap hF) ∩ ball x r) = ENNReal.ofReal r ^ k := by
  have hlevel :
      range (d.limitMap hF) ∩ ball x r ∩ {y |
        (∫⁻ s in Icc (c y) 2,
          coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
              ((0 : ℝ≥0) : ℝ≥0∞)} =
        range (d.limitMap hF) ∩ ball x r := by
    apply Set.Subset.antisymm inter_subset_left
    intro y hy
    refine ⟨hy, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [hF.lintegral_sq_coherenceError_eq_zero_of_zero_error
      (hball hy.2) (by norm_num : (10 : ℝ) ≤ 10 ^ 13) le_rfl]
    exact zero_le
  apply le_antisymm
  · have hupper := d.sphericalHausdorffMeasure_limitMap_dini_level_le_of_mem_range
      hF (by simp) (by simp) hxrange hr hball 0
    dsimp only at hupper
    rw [hlevel] at hupper
    simpa using hupper
  · have hlower := d.nearSharp_pow_le_sphericalHausdorffMeasure_limitMap_inter_ball
      hF hxrange hr hball (by simp)
    simpa using hlower

/-- Finite scalar normalization preserves the exact zero-error volume.
In particular, the Euclidean unit-ball weight gives the book normalization. -/
theorem smul_sphericalHausdorffMeasure_limitMap_inter_ball_eq_of_zero_error
    (ω : ℝ≥0) {x : E} (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1) :
    ((ω : ℝ≥0∞) • (Measure.sphericalHausdorffMeasure k : Measure E))
      (range (d.limitMap hF) ∩ ball x r) =
        (ω : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
  rw [Measure.smul_apply, smul_eq_mul,
    d.sphericalHausdorffMeasure_limitMap_inter_ball_eq_of_zero_error
      hF hxrange hr hball]

end Reifenberg.CutoffData

end

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg

/-- A chord bound with a coefficient fixed before the small parameter. -/
private theorem one_add_mul_mul_exp_le_chord {C δ : ℝ}
    (hC : 0 ≤ C) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    (1 + C * δ) * Real.exp (C * δ) ≤
      1 + ((1 + C) * Real.exp C - 1) * δ := by
  have hchord : Real.exp (C * δ) ≤ 1 + (Real.exp C - 1) * δ := by
    calc
      Real.exp (C * δ) = Real.exp ((1 - δ) • (0 : ℝ) + δ • C) := by
        simp only [smul_eq_mul]
        congr 1
        ring
      _ ≤ (1 - δ) • Real.exp 0 + δ • Real.exp C :=
        convexOn_exp.2 (mem_univ _) (mem_univ _) (sub_nonneg.mpr hδ₁)
          hδ₀ (by ring)
      _ = 1 + (Real.exp C - 1) * δ := by
        rw [Real.exp_zero]
        simp only [smul_eq_mul]
        ring
  have hexp : 0 ≤ Real.exp C - 1 := sub_nonneg.mpr (Real.one_le_exp hC)
  have hsq : δ ^ 2 ≤ δ := by
    nlinarith only [mul_nonneg hδ₀ (sub_nonneg.mpr hδ₁)]
  have hcross := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC hexp)
  calc
    _ ≤ (1 + C * δ) * (1 + (Real.exp C - 1) * δ) :=
      mul_le_mul_of_nonneg_left hchord (by positivity)
    _ ≤ _ := by nlinarith only [hcross]

/-- A small actual integrated coherence gives near-unit two-sided volume.
The source data and canonical measure are those of the same dimensional
stopped-image theorem. The integral hypothesis supplies its own finiteness;
no volume or finite-mass premise is assumed. -/
theorem exists_dimensional_stopped_image_near_unit_volume_constants (m : ℕ) :
    ∃ M₁ M₂ : ℝ≥0, ∃ C : ℝ, ∃ ε : ℝ≥0,
      0 < C ∧ 0 < ε ∧
      (∀ c : EuclideanSpace ℝ (Fin m) → ℝ, Nonempty (CutoffData c M₁ M₂)) ∧
      ∀ (c : EuclideanSpace ℝ (Fin m) → ℝ) (d : CutoffData c M₁ M₂)
        (k : ℕ) (δ : ℝ≥0)
        (L : EuclideanSpace ℝ (Fin m) → ℝ →
          AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)))
        (hF : IsReifenbergSubspaceFamily k δ c L),
        δ ≤ ε →
        ∀ (x : EuclideanSpace ℝ (Fin m)), x ∈ range (d.limitMap hF) →
        ∀ r : ℝ, 0 < r → ball x r ⊆ ball (0 : EuclideanSpace ℝ (Fin m)) 1 →
        let ω : ℝ≥0 := (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toNNReal
        let μ : Measure (EuclideanSpace ℝ (Fin m)) :=
          (ω : ℝ≥0∞) • Measure.sphericalHausdorffMeasure k
        let T := range (d.limitMap hF) ∩ ball x r
        let J := ∫⁻ y in T,
          ∫⁻ s in Icc (c y) (2 * r),
            coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
              ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) ∂μ
        J ≤ ENNReal.ofReal ((δ : ℝ) ^ 2) * ENNReal.ofReal r ^ k →
        (ω : ℝ≥0∞) * ENNReal.ofReal (1 - C * δ) * ENNReal.ofReal r ^ k ≤ μ T ∧
        μ T ≤ (ω : ℝ≥0∞) * ENNReal.ofReal (1 + C * δ) *
          ENNReal.ofReal r ^ k := by
  obtain ⟨M₁, M₂, C, ε, hC, hε, hdata, hvolume⟩ :=
    exists_dimensional_stopped_image_volume_constants m
  let D : ℝ := (1 + C) * Real.exp C - 1
  have hCD : C ≤ D := by
    have h := mul_le_mul_of_nonneg_left (Real.one_le_exp hC.le)
      (show 0 ≤ 1 + C by linarith)
    dsimp only [D]
    nlinarith only [h]
  have hD : 0 < D := hC.trans_le hCD
  refine ⟨M₁, M₂, D, min ε 1, hD, lt_min hε (by norm_num), hdata, ?_⟩
  intro c d k δ L hF hδε x hx r hr hball
  let ω : ℝ≥0 := (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toNNReal
  let μ : Measure (EuclideanSpace ℝ (Fin m)) :=
    (ω : ℝ≥0∞) • Measure.sphericalHausdorffMeasure k
  let T := range (d.limitMap hF) ∩ ball x r
  let J : ℝ≥0∞ := ∫⁻ y in T,
    ∫⁻ s in Icc (c y) (2 * r),
      coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) ∂μ
  change J ≤ ENNReal.ofReal ((δ : ℝ) ^ 2) * ENNReal.ofReal r ^ k →
    (ω : ℝ≥0∞) * ENNReal.ofReal (1 - D * δ) * ENNReal.ofReal r ^ k ≤ μ T ∧
      μ T ≤ (ω : ℝ≥0∞) * ENNReal.ofReal (1 + D * δ) * ENNReal.ofReal r ^ k
  intro hJ
  by_cases hzero : δ = 0
  · subst δ
    have heq := d.smul_sphericalHausdorffMeasure_limitMap_inter_ball_eq_of_zero_error
      hF ω hx hr hball
    change μ T = (ω : ℝ≥0∞) * ENNReal.ofReal r ^ k at heq
    simpa only [NNReal.coe_zero, mul_zero, sub_zero, add_zero,
      ENNReal.ofReal_one, mul_one] using And.intro heq.ge heq.le
  have hδ : 0 < δ := lt_of_le_of_ne zero_le (Ne.symm hzero)
  have hδε₀ : δ ≤ ε := hδε.trans (min_le_left _ _)
  have hδ₁ : (δ : ℝ) ≤ 1 := by
    exact_mod_cast hδε.trans (min_le_right _ _)
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hbound_ne_top : ENNReal.ofReal ((δ : ℝ) ^ 2) * ENNReal.ofReal r ^ k ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hJfinite : J ≠ ∞ := ne_top_of_le_ne_top hbound_ne_top hJ
  have hJR : J.toReal ≤ (δ : ℝ) ^ 2 * r ^ k := by
    have h := ENNReal.toReal_mono hbound_ne_top hJ
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (sq_nonneg (δ : ℝ)), ENNReal.toReal_ofReal hr.le] using h
  have hA : J.toReal / r ^ k ≤ (δ : ℝ) ^ 2 :=
    (div_le_iff₀ (pow_pos hr k)).mpr hJR
  have hrate : C * (J.toReal / r ^ k) / δ ≤ C * δ := by
    apply (div_le_iff₀ hδR).mpr
    have h := mul_le_mul_of_nonneg_left hA hC.le
    nlinarith only [h]
  have hbounds := hvolume c d k δ L hF hδ hδε₀ x hx r hr hball
  change (ω : ℝ≥0∞) * ENNReal.ofReal (1 - C * δ) * ENNReal.ofReal r ^ k ≤ μ T ∧
    (J ≠ ∞ → μ T ≤ ENNReal.ofReal ((ω : ℝ) * (1 + C * δ) *
      Real.exp (C * (J.toReal / r ^ k) / δ)) * ENNReal.ofReal r ^ k) at hbounds
  constructor
  · have hfactor : ENNReal.ofReal (1 - D * δ) ≤ ENNReal.ofReal (1 - C * δ) :=
      ENNReal.ofReal_le_ofReal
        (sub_le_sub_left (mul_le_mul_of_nonneg_right hCD δ.coe_nonneg) 1)
    exact (mul_le_mul' (mul_le_mul' le_rfl hfactor) le_rfl).trans hbounds.1
  · have hscalar : (ω : ℝ) * (1 + C * δ) *
        Real.exp (C * (J.toReal / r ^ k) / δ) ≤ (ω : ℝ) * (1 + D * δ) := by
      calc
        _ ≤ (ω : ℝ) * (1 + C * δ) * Real.exp (C * δ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) (by positivity)
        _ = (ω : ℝ) * ((1 + C * δ) * Real.exp (C * δ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (one_add_mul_mul_exp_le_chord hC.le δ.coe_nonneg hδ₁) ω.coe_nonneg
    have h := (hbounds.2 hJfinite).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hscalar) le_rfl)
    simpa only [ENNReal.ofReal_mul ω.coe_nonneg,
      ENNReal.ofReal_coe_nnreal] using h

end Reifenberg
end
