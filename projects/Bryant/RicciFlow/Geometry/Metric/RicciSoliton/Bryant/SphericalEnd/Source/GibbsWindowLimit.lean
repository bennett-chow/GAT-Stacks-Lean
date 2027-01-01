/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PotentialCoreBounds

/-! # Removing the compact-core threshold and potential mesh in the localized Gibbs bound -/
noncomputable section
open Set Filter Topology Real
open scoped Topology
namespace BryantBlueprint

/-- Replace the mass of the selected cores by a strictly smaller threshold, and
their test moments by the upper bounds on the original window. -/
theorem core_gibbs_le_window {p q A M z Z V : ℝ} (hq : 0 < q) (hp : q ≤ p)
    (hM : 0 ≤ M) (ha : A ≤ M) (hz : 0 < z) (hZ : z ≤ Z) (hV : 0 ≤ V) :
    A/p + log (z/p) + sqrt ((1-p)/p*V) ≤ M/q + log (Z/q) + sqrt ((1-q)/q*V) := by
  have hpp := hq.trans_le hp
  have h₁ := (div_le_div_of_nonneg_right ha hpp.le).trans (div_le_div_of_nonneg_left hM hq hp)
  have h₂ := log_le_log (div_pos hz hpp) ((div_le_div_of_nonneg_right hZ hpp.le).trans
    (div_le_div_of_nonneg_left (hz.le.trans hZ) hq hp))
  have h₃ : (1-p)/p ≤ (1-q)/q := by
    rw [sub_div,sub_div,div_self hpp.ne',div_self hq.ne']
    exact sub_le_sub_right (one_div_le_one_div_of_le hq hp) _
  exact add_le_add (add_le_add h₁ h₂) (sqrt_le_sqrt (mul_le_mul_of_nonneg_right h₃ hV))

/-- Passing to arbitrarily fine bins and exhausting the window recovers its true mass. -/
theorem gibbs_le_of_all_mesh_and_threshold {H m M Z V : ℝ} (hm : 0 < m) (hZ : 0 < Z)
    (hh : ∀ q ∈ Ioo 0 m, ∀ δ > (0 : ℝ),
      H ≤ M / q + log (exp δ * Z / q) + sqrt ((1 - q) / q * V)) :
    H ≤ M/m + log (Z/m) + sqrt ((1-m)/m*V) := by
  have hq (q : ℝ) (hq : q ∈ Ioo 0 m) :
      H ≤ M/q + log (Z/q) + sqrt ((1-q)/q*V) := by
    let f (δ : ℝ) := M/q + log (exp δ*Z/q) + sqrt ((1-q)/q*V)
    have hlim : ContinuousAt f 0 := by
      have hqp := hq.1
      dsimp only [f]
      fun_prop (disch := positivity)
    have ht := hlim.continuousWithinAt (s := Ioi 0)
    have h : H ≤ f 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hh q hq δ hδ)
    simpa only [f,Real.exp_zero,one_mul] using h
  let f (q : ℝ) := M/q + log (Z/q) + sqrt ((1-q)/q*V)
  have hlim : ContinuousAt f m := by
    dsimp only [f]
    fun_prop (disch := positivity)
  change H ≤ f m
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (hlim.continuousWithinAt (s := Iio m))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hm)] with q hl hu
  exact hq q ⟨hu,hl⟩

end BryantBlueprint
