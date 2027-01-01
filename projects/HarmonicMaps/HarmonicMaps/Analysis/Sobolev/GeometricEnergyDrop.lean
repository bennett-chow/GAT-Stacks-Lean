/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyDensityLimit

/-!
# Adjacent regularized-energy windows and the actual density

Stationarity bounds one factor-four drop by the next, with exact coefficient
4^d. The zero stopping radius uses the genuine positive-radius limit.
Source: Chow--Jiang--Naber, v49 Chapter8, `e:annular:shifted_drop`.
-/

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- On consecutive factor-four windows the exact comparison coefficient is
4^d, independently of the center and radius. -/
theorem IsDomainStationary.regularizedEnergy_fourfold_drop_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (x : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball x (16 * r) ⊆ Ω) :
    regularizedDirichletEnergy hu x (4 * r) - regularizedDirichletEnergy hu x r ≤
      (4 : ℝ) ^ d * (regularizedDirichletEnergy hu x (16 * r) -
        regularizedDirichletEnergy hu x (4 * r)) := by
  have hh := h.regularizedDirichletEnergy_inner_drop_mul_le_outer_drop hd hΩ hΩb x
    hr (by linarith only [hr] : r ≤ 4 * r)
    (by linarith only [hr] : 4 * r ≤ 16 * r) hball
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < (4 * r) ^ (-(d : ℝ)) - (16 * r) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by positivity)
      (by linarith only [hr]) (neg_neg_of_pos hd'))
  have hid : r ^ (-(d : ℝ)) - (4 * r) ^ (-(d : ℝ)) =
      (4 : ℝ) ^ d * ((4 * r) ^ (-(d : ℝ)) - (16 * r) ^ (-(d : ℝ))) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) hr.le]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), Real.rpow_natCast]
    have hpow : (16 : ℝ) ^ d = ((4 : ℝ) ^ d) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [hpow]
    field_simp
  rw [hid] at hh
  apply (mul_le_mul_iff_right₀ hden).mp
  convert hh using 1
  ring

/-- A genuine positive-radius density limit is below every admissible
positive-radius energy. The radius-zero algebraic expression is not used. -/
theorem IsDomainStationary.regularizedEnergy_density_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (x : E) {L R : ℝ} (hL : Tendsto (regularizedDirichletEnergy hu x)
      (𝓝[>] 0) (𝓝 L)) (hR : 0 < R) (hball : Metric.ball x R ⊆ Ω) :
    L ≤ regularizedDirichletEnergy hu x R := by
  apply le_of_tendsto hL
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr hrR
  exact h.monotoneOn_regularizedDirichletEnergy hΩ hΩb x hball
    ⟨hr, hrR.le⟩ ⟨hR, le_rfl⟩ hrR.le

/-- Both interpretations of the stopping baseline give the lower bound
needed above a cutoff. A zero cutoff uses the actual density limit. -/
theorem IsDomainStationary.stopping_baseline_le_regularizedEnergy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (x : E) {c L r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hcr : c ≤ r)
    (hball : Metric.ball x r ⊆ Ω)
    (hzero : c = 0 → Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 L))
    (hpos : 0 < c → L = regularizedDirichletEnergy hu x c) :
    L ≤ regularizedDirichletEnergy hu x r := by
  rcases eq_or_lt_of_le hc with hcz | hcp
  · exact h.regularizedEnergy_density_le hΩ hΩb x (hzero hcz.symm) hr hball
  · rw [hpos hcp]
    exact h.monotoneOn_regularizedDirichletEnergy hΩ hΩb x hball
      ⟨hcp, hcr⟩ ⟨hr, le_rfl⟩ hcr

end DeGiorgi
