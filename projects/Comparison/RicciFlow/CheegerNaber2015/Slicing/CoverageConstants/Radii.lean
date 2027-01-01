/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! Source, direction, and target radii for near-full Euclidean image coverage. -/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace DifferentialGeometry

/-- A single slightly smaller target ball leaves arbitrarily small Euclidean
volume in the annulus, uniformly in its center and also for zero target rank. -/
theorem exists_slicing_target_radius (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ y : EuclideanSpace ℝ (Fin k),
      volume (ball y 1 \ ball y ρ) < ENNReal.ofReal ε := by
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hlim : Tendsto (fun r : ℝ => V - r ^ k * V) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => V - r ^ k * V) := by fun_prop
    have hh := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa only [one_pow, one_mul, sub_self] using hh
  have he := hlim.eventually (eventually_lt_nhds hε)
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlt : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  obtain ⟨ρ, hρ, hr, hsmall⟩ := (hpos.and (hlt.and he)).exists
  refine ⟨ρ, hρ, hr, fun y => ?_⟩
  have hfin : volume (ball y 1 \ ball y ρ) ≠ ⊤ :=
    (measure_mono sdiff_subset).trans_lt measure_ball_lt_top |>.ne
  rw [← ENNReal.ofReal_toReal hfin]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  change volume.real (ball y 1 \ ball y ρ) < ε
  rw [measureReal_sdiff (ball_subset_ball hr.le) isOpen_ball.measurableSet measure_ball_lt_top.ne,
    Measure.addHaar_real_ball_center volume y 1]
  have hm : volume.real (ball y ρ) = ρ ^ k * V := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume y hρ, ENNReal.toReal_mul]
    simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofReal (pow_nonneg hρ.le _)]
    rfl
  rwa [hm]

/-- Given an inner target radius and a source oscillation constant, choose
positive source radius, matrix tolerance and direction radius so that every
missed inner value is visible from every initial point. -/
theorem exists_slicing_direction_radii {ρ L : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hL : 1 ≤ L) :
    ∃ τ θ a : ℝ, 0 < τ ∧ τ < 1 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < a ∧ a ≤ 1 ∧
      ρ + L * τ ≤ a ∧ τ + (1 + 2 * θ) * a < 1 := by
  let w := 1 - ρ
  have hw : 0 < w := sub_pos.mpr hρ1
  have hw1 : w < 1 := by dsimp [w]; linarith
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let τ := w / (16 * L)
  let θ := w / 16
  let a := (1 + ρ) / 2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hLt : L * τ = w / 16 := by dsimp [τ]; field_simp
  have ht : τ ≤ w / 16 := by
    rw [← hLt]
    exact le_mul_of_one_le_left hτ.le hL
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  refine ⟨τ, θ, a, hτ, by linarith, hθ, by dsimp [θ]; linarith, ha, ha1, ?_, ?_⟩
  · rw [hLt]
    dsimp [a, w]
    linarith
  · have hc := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ 2 * θ by positivity)
    dsimp [a, θ, w] at hc ht ⊢
    linarith

end DifferentialGeometry
