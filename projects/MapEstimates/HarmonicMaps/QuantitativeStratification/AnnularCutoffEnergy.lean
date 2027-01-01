/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyDensityLimit
import HarmonicMaps.Analysis.MonotoneDecrements
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import HarmonicMaps.Analysis.Sobolev.GeometricEnergyDrop

/-!
# Energy summation above a transported stopping cutoff

The factor-four shift puts every retained lower endpoint above the cutoff.
Selected telescoping covers finite, infinite and empty selections.
Source: Chow--Jiang--Naber, v49 Chapter8, `e:annular:shifted_drop`.
-/

open Set MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The actual energy drops whose radii are only within a factor three of
the stopping cutoff still have a uniform sum. The factor-four shift keeps
every lower endpoint above that cutoff and every upper endpoint below two.
A zero cutoff is interpreted by the genuine positive-radius density limit. -/
theorem IsDomainStationary.tsum_regularizedEnergy_drop_above_third_cutoff_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (x : E) (hball : Metric.ball x 2 ⊆ Ω)
    {c L δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hzero : c = 0 → Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 L))
    (hpos : 0 < c → L = regularizedDirichletEnergy hu x c)
    (hpinch : regularizedDirichletEnergy hu x 2 - L ≤ δ) :
    (∑' j : ℕ, if c < 3 * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j) then
      ENNReal.ofReal (regularizedDirichletEnergy hu x
        (4 * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)) -
        regularizedDirichletEnergy hu x ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j))
      else 0) ≤ ENNReal.ofReal ((4 : ℝ) ^ d * δ) := by
  classical
  let r : ℕ → ℝ := fun j => (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j
  let R : ℕ → ℝ := fun j => 2 * (1 / 4 : ℝ) ^ j
  let f : ℕ → ℝ := fun j => regularizedDirichletEnergy hu x (R j)
  let p : ℕ → Prop := fun j => c < 3 * r j
  have hr (j : ℕ) : 0 < r j := by dsimp only [r]; positivity
  have hR (j : ℕ) : 0 < R j := by dsimp only [R]; positivity
  have hR2 (j : ℕ) : R j ≤ 2 := by
    exact mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2)
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
  have h16 (j : ℕ) : 16 * r j = R j := by dsimp only [r, R]; ring
  have h4 (j : ℕ) : 4 * r j = R (j + 1) := by
    dsimp only [r, R]
    rw [pow_succ]
    ring
  have hf : Antitone f := by
    intro i j hij
    exact h.monotoneOn_regularizedDirichletEnergy hΩ hΩb x hball
      ⟨hR j, hR2 j⟩ ⟨hR i, hR2 i⟩
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) ≤ 1) hij) (by norm_num))
  have hL (j : ℕ) (hj : p j) : L ≤ f (j + 1) := by
    apply h.stopping_baseline_le_regularizedEnergy hΩ hΩb x hc (hR (j + 1))
      ?_ ((Metric.ball_subset_ball (hR2 (j + 1))).trans hball) hzero hpos
    rw [← h4]
    have hh : c < 3 * r j := hj
    linarith only [hh, hr j]
  have hs := hf.tsum_selected_sub_succ_le p L hL
  have hp : max (f 0 - L) 0 ≤ δ := by
    apply max_le _ hδ
    simpa only [f, R, pow_zero, mul_one] using hpinch
  have hdrop (j : ℕ) : ENNReal.ofReal
      (regularizedDirichletEnergy hu x (4 * r j) - regularizedDirichletEnergy hu x (r j)) ≤
        ENNReal.ofReal ((4 : ℝ) ^ d) * ENNReal.ofReal (f j - f (j + 1)) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) d)]
    apply ENNReal.ofReal_le_ofReal
    have hh := h.regularizedEnergy_fourfold_drop_le hd hΩ hΩb x (hr j)
      ((Metric.ball_subset_ball (by rw [h16]; exact hR2 j)).trans hball)
    simpa only [h16, h4, f] using hh
  calc
    _ ≤ ∑' j, ENNReal.ofReal ((4 : ℝ) ^ d) *
        (if p j then ENNReal.ofReal (f j - f (j + 1)) else 0) := by
      apply ENNReal.tsum_le_tsum
      intro j
      by_cases hj : p j
      · simpa only [p, r, ite_eq_left hj] using hdrop j
      · simp only [p, r] at hj
        simp only [p, r, ite_eq_right hj, mul_zero, le_refl]
    _ = ENNReal.ofReal ((4 : ℝ) ^ d) *
        ∑' j, if p j then ENNReal.ofReal (f j - f (j + 1)) else 0 := by
      rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d) * ENNReal.ofReal (max (f 0 - L) 0) :=
      mul_le_mul_right hs _
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d) * ENNReal.ofReal δ :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hp) _
    _ = ENNReal.ofReal ((4 : ℝ) ^ d * δ) :=
      (ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) d)).symm

end DeGiorgi
