/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LocalDiniMass
import HarmonicMaps.Geometry.Reifenberg.CutoffTruncation
import HarmonicMaps.MeasureTheory.LevelSetMass

import HarmonicMaps.Analysis.SpecialFunctions.ExpInequalities

/-!
# Actual local mass at a fixed positive Dini threshold

The threshold is independent of the geometric error
and the integrated-error bound. Sharp actual-centered sublevels and the
existing direct Markov decomposition give the estimate without a finite-mass
premise. The case of zero geometric error remains allowed.
Source: working revision2026-10-26-v94, Chapter6,
`c:reifenberg:fixed_threshold_upper_mass`.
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

/-- A fixed positive threshold controls actual local mass by a sharp sublevel
and the actual integrated coherence divided by that threshold. -/
theorem sphericalHausdorffMeasure_limitMap_inter_ball_le_of_fixed_dini_threshold
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      B₂ * δ ≤ 1 / 100000)
    {x : E} (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1)
    (A b : ℝ≥0) (hb : 0 < b)
    (hJ : (∫⁻ y in range (d.limitMap hF) ∩ ball x r,
      ∫⁻ s in Icc (c y) (2 * r),
        coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
        ∂(Measure.sphericalHausdorffMeasure k : Measure E)) ≤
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
    let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C₁ * ((δ : ℝ) + b)))
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (d.limitMap hF) ∩ ball x r) ≤
      ((Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) + (A : ℝ≥0∞) / b) *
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
  let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C₁ * ((δ : ℝ) + b)))
  let μ : Measure E := Measure.sphericalHausdorffMeasure k
  let T := range (d.limitMap hF) ∩ ball x r
  let I : E → ℝ≥0∞ := fun y => ∫⁻ s in Icc (c y) (2 * r),
    coherenceError (ball 0 1) c L y s ((10 : ℝ) ^ 13) ^ 2
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  let J := ∫⁻ y in T, I y ∂μ
  change μ T ≤ ((Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) +
    (A : ℝ≥0∞) / b) * ENNReal.ofReal r ^ k
  have hbzero : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hb.ne'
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
  change μ (T ∩ {y | I y ≤ (b : ℝ≥0∞)}) ≤
    (Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k at hlevel
  have hbad : J / (b : ℝ≥0∞) ≤
      ((A : ℝ≥0∞) / b) * ENNReal.ofReal r ^ k := by
    calc
      _ = J * (b : ℝ≥0∞)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((A : ℝ≥0∞) * ENNReal.ofReal r ^ k) * (b : ℝ≥0∞)⁻¹ :=
        mul_le_mul' (show J ≤ (A : ℝ≥0∞) * ENNReal.ofReal r ^ k from hJ) le_rfl
      _ = _ := by rw [div_eq_mul_inv]; ac_rfl
  have hmarkov := MeasureTheory.measure_le_sublevel_add_setLIntegral_div μ T hmT
    hbzero (ENNReal.coe_ne_top (r := b))
  calc
    μ T ≤ μ (T ∩ {y | I y ≤ (b : ℝ≥0∞)}) + J / (b : ℝ≥0∞) := hmarkov
    _ ≤ (Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) * ENNReal.ofReal r ^ k +
        ((A : ℝ≥0∞) / b) * ENNReal.ofReal r ^ k := add_le_add hlevel hbad
    _ = _ := by rw [add_mul]

end Reifenberg.CutoffData
end

/-!
# Fixed-threshold mass on the literal canonical finite image

The limit-map theorem above is applied to the canonical truncation.
The actual truncated data have the same derivative budgets, and the coarse
fallback identifies the seed. No independently chosen floored carrier or
new mass premise is introduced. The checked fixed-threshold proof is reused.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- A fixed positive Dini threshold bounds the same original finite image at
N+1, using its literal stage floor and the original derivative budgets. -/
theorem sphericalHausdorffMeasure_finiteImage_inter_ball_le_of_fixed_dini_threshold
    (P : AffineSubspace ℝ E)
    (hconstant : ∀ s, 1 ≤ s → s < 2 → L 0 s = P)
    (N : ℕ) (hN : 0 < N)
    (hreg :
      let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
      let B₁ := F B₀
      let B₂ := F B₁
      B₂ * δ ≤ 1 / 100000)
    {x : E} (hxrange : x ∈ d.finiteImage hF (N + 1))
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1)
    (A b : ℝ≥0) (hb : 0 < b)
    (hJ : (∫⁻ y in d.finiteImage hF (N + 1) ∩ ball x r,
      ∫⁻ s in Icc (max (c y) (2 * (1 / 1000 : ℝ) ^ N)) (2 * r),
        coherenceError (ball 0 1) (fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N))
          L y s ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
        ∂(Measure.sphericalHausdorffMeasure k : Measure E)) ≤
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
    let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C₁ * ((δ : ℝ) + b)))
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (d.finiteImage hF (N + 1) ∩ ball x r) ≤
      ((Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) + (A : ℝ≥0∞) / b) *
        ENNReal.ofReal r ^ k := by
  have hFN := hF.max_stage_cutoff N hN
  have hfloor : 2 * (1 / 1000 : ℝ) ^ N < 2 :=
    (le_max_right (c 0) _).trans_lt
      (hFN.cutoff_bounds 0 (mem_ball_self (by norm_num))).2
  have hseed := hF.seed_eq_max_cutoff_of_constant_coarse
    (by positivity : 0 ≤ 2 * (1 / 1000 : ℝ) ^ N) hfloor P hconstant
  have hident := d.range_limitMap_truncate_eq_finiteImage hF N hN hseed
  have hxN := hxrange
  rw [← hident] at hxN
  have hJN := hJ
  rw [← hident] at hJN
  have hout :=
    (d.truncate N).sphericalHausdorffMeasure_limitMap_inter_ball_le_of_fixed_dini_threshold
      hFN hreg hxN hr hball A b hb hJN
  simpa only [hident] using hout

end Reifenberg.CutoffData
end

/-!
# Uniform error budgets for actual finite-image mass

A positive Markov threshold is chosen internally before
the two small error budgets, rank, family and stage. The actual local coherence
integral is an explicit input. This is an integrated-coherence corollary, not
the harmonic restoration theorem or a stage-uniform mass induction.

The original cutoff data, canonical stage floor and seed are retained. No finite
mass premise, positive geometric error or positive rank is required.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg

private theorem finite_threshold_coefficient_eq_ofReal
    (k : ℕ) (Γ Λ E b : ℝ≥0) (hb : 0 < b) :
    (Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) + (E : ℝ≥0∞) / b =
      ENNReal.ofReal ((Γ : ℝ) ^ k * (Λ : ℝ) ^ (2 * k) + (E : ℝ) / b) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow Γ.coe_nonneg,
    ENNReal.ofReal_pow Λ.coe_nonneg,
    ENNReal.ofReal_div_of_pos (show (0 : ℝ) < b from hb)]
  simp only [ENNReal.ofReal_coe_nnreal]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fixed derivative budgets and polynomial error coefficients admit positive
error budgets that give coefficient seven quarters on the actual finite image.
The rank may be any natural number at most d, including zero. The integrated
coherence premise uses the literal canonical cutoff and the same carrier. -/
theorem exists_pos_budgets_finiteImage_mass_le_of_integrated_coherence
    (M₁ M₂ : ℝ≥0) (d : ℕ) {P Q Lloss : ℝ}
    (hP : 0 < P) (hQ : 0 ≤ Q) (hLloss : 0 ≤ Lloss) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₂ := F (F B₀)
    ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∃ ζ₀ : ℝ, 0 < ζ₀ ∧
      ∀ (k : ℕ), k ≤ d →
      ∀ (c : E → ℝ) (D : CutoffData c M₁ M₂) (Δ : ℝ≥0) (ζ : ℝ)
        (L : E → ℝ → AffineSubspace ℝ E)
        (hF : IsReifenbergSubspaceFamily k Δ c L),
      B₂ * Δ ≤ 1 / 100000 → (Δ : ℝ) ≤ Δ₀ → 0 ≤ ζ → ζ ≤ ζ₀ →
      ∀ (Pcoarse : AffineSubspace ℝ E),
      (∀ s, 1 ≤ s → s < 2 → L 0 s = Pcoarse) →
      ∀ (N : ℕ), 0 < N →
      ∀ (x : E), x ∈ D.finiteImage hF (N + 1) →
      ∀ (r : ℝ), 0 < r → ball x r ⊆ ball (0 : E) 1 →
      (∫⁻ y in D.finiteImage hF (N + 1) ∩ ball x r,
        ∫⁻ s in Icc (max (c y) (2 * (1 / 1000 : ℝ) ^ N)) (2 * r),
          coherenceError (ball 0 1) (fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N))
            L y s ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
          ∂(Measure.sphericalHausdorffMeasure k : Measure E)) ≤
        ENNReal.ofReal (P * ζ + P * Lloss * Δ + Q * (Δ : ℝ) ^ 2) *
          ENNReal.ofReal r ^ k →
      (Measure.sphericalHausdorffMeasure k : Measure E)
        (D.finiteImage hF (N + 1) ∩ ball x r) ≤
          (7 / 4 : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₂ := F (F B₀)
  let C₀ := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
    128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
  let C₁ := (C₀ + 4096 * (squashDistortionBound M₁ M₂ : ℝ)) *
    (1 + 16 * Real.log 100)
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog100 : 0 ≤ Real.log (100 : ℝ) := Real.log_nonneg (by norm_num)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  obtain ⟨b, hb, Δ₀, hΔ₀, ζ₀, hζ₀, hscalar⟩ :=
    Real.exists_pos_budgets_pow_mul_exp_add_le d
      (B := 200 * (B₂ : ℝ)) (C := C₁) (Q := Q) (L := Lloss) (P := P)
      (by positivity) hC₁ hQ hLloss hP
  refine ⟨Δ₀, hΔ₀, ζ₀, hζ₀, ?_⟩
  intro k hk c D Δ ζ L hF hreg hΔ hζ hζ₀' Pcoarse hconstant N hN x hx r hr hball hJ
  let err : ℝ≥0 := ⟨P * ζ + P * Lloss * Δ + Q * (Δ : ℝ) ^ 2, by positivity⟩
  let bN : ℝ≥0 := ⟨b, hb.le⟩
  have hbN : 0 < bN := hb
  have herr : (err : ℝ≥0∞) =
      ENNReal.ofReal (P * ζ + P * Lloss * Δ + Q * (Δ : ℝ) ^ 2) := by
    exact ENNReal.coe_nnreal_eq err
  rw [← herr] at hJ
  have hmass := D.sphericalHausdorffMeasure_finiteImage_inter_ball_le_of_fixed_dini_threshold
    hF Pcoarse hconstant N hN hreg hx hr hball err bN hbN hJ
  let Γ : ℝ≥0 := 1 + 200 * B₂ * Δ
  let Λ : ℝ≥0 := Real.toNNReal (Real.exp (C₁ * ((Δ : ℝ) + b)))
  change (Measure.sphericalHausdorffMeasure k : Measure E)
      (D.finiteImage hF (N + 1) ∩ ball x r) ≤
        ((Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) + (err : ℝ≥0∞) / bN) *
          ENNReal.ofReal r ^ k at hmass
  have hΓ : (Γ : ℝ) = 1 + (200 * (B₂ : ℝ)) * Δ := by
    simp only [Γ, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat]
  have hΛ : (Λ : ℝ) = Real.exp (C₁ * ((Δ : ℝ) + b)) :=
    Real.coe_toNNReal _ (Real.exp_pos _).le
  have hΛpow : (Λ : ℝ) ^ (2 * k) =
      Real.exp (2 * k * C₁ * ((Δ : ℝ) + b)) := by
    rw [hΛ, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hreal := hscalar k hk Δ ζ Δ.coe_nonneg hΔ hζ hζ₀'
  have hcoefficient : (Γ : ℝ≥0∞) ^ k * (Λ : ℝ≥0∞) ^ (2 * k) +
      (err : ℝ≥0∞) / bN ≤ (7 / 4 : ℝ≥0∞) := by
    calc
      _ = ENNReal.ofReal ((Γ : ℝ) ^ k * (Λ : ℝ) ^ (2 * k) + (err : ℝ) / bN) :=
        finite_threshold_coefficient_eq_ofReal k Γ Λ err bN hbN
      _ ≤ ENNReal.ofReal (7 / 4 : ℝ) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hΓ, hΛpow]
        exact hreal
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
        norm_num
  exact hmass.trans (mul_le_mul' hcoefficient le_rfl)

end Reifenberg
end
