/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyDrop
import Mathlib.Topology.Order.Monotone

/-!
# Small-scale energy density and vanishing radial moments

Stationarity gives a finite nonnegative limit of regularized energy at an
interior point. Every fixed multiplicative scale window then has vanishing
energy drop, and the quantitative drop bound forces the normalized radial
moment to tend to zero.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents`(2),
`eq 4.14 04192025` and the following radial estimate, snapshot `received-2026-10-23`.
-/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Regularized energy has a finite nonnegative limit as positive radii shrink to zero. -/
theorem IsDomainStationary.exists_regularizedEnergy_density
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (b : E) {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball b ρ ⊆ Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (regularizedDirichletEnergy hu b) (𝓝[>] 0) (𝓝 L) := by
  have hm := (h.monotoneOn_regularizedDirichletEnergy hΩ hΩb b hball).mono
    Ioo_subset_Ioc_self
  have hb : BddBelow (regularizedDirichletEnergy hu b '' Ioo 0 ρ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact regularizedDirichletEnergy_nonneg hu b hr.1.le
  have ht := hm.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hρ) hb
  refine ⟨_, ?_, ht⟩
  apply le_csInf ((nonempty_Ioo.mpr hρ).image _)
  rintro _ ⟨r, hr, rfl⟩
  exact regularizedDirichletEnergy_nonneg hu b hr.1.le

/-- Every fixed positive multiplicative scale window has vanishing regularized energy drop. -/
theorem IsDomainStationary.tendsto_regularizedEnergy_scale_sub
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (b : E) {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball b ρ ⊆ Ω)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    Tendsto (fun i => regularizedDirichletEnergy hu b (C * r i) -
      regularizedDirichletEnergy hu b (c * r i)) atTop (𝓝 0) := by
  obtain ⟨L, _, hL⟩ := h.exists_regularizedEnergy_density hΩ hΩb b hρ hball
  have ht (a : ℝ) (ha : 0 < a) : Tendsto (fun i => a * r i) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [mul_zero] using hlim.const_mul a,
      Eventually.of_forall fun i => mul_pos ha (hr i)⟩
  simpa only [Function.comp_def, sub_self] using (hL.comp (ht C hC)).sub (hL.comp (ht c hc))

/-- The source radial moment, normalized by r⁻ᵈ, vanishes at small scales.
The dimension range matches the checked dyadic coefficient 3/d. -/
theorem IsDomainStationary.tendsto_scaled_radial_energy_zero
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 2 ≤ d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (b : E) {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball b ρ ⊆ Ω)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => r i ^ (-(d : ℝ)) *
      ∫ x in Metric.ball b (r i), ‖weakDifferential hu x (x - b)‖ ^ 2) atTop (𝓝 0) := by
  have hgap := h.tendsto_regularizedEnergy_scale_sub hΩ hΩb b hρ hball hr hlim
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
  simp only [one_mul] at hgap
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc : (0 : ℝ) < 3 / d := div_pos (by norm_num) hdpos
  have hbound : ∀ᶠ i in atTop,
      r i ^ (-(d : ℝ)) *
          (∫ x in Metric.ball b (r i), ‖weakDifferential hu x (x - b)‖ ^ 2) ≤
        (regularizedDirichletEnergy hu b (2 * r i) -
          regularizedDirichletEnergy hu b (r i)) / (3 / d) := by
    filter_upwards [(tendsto_order.mp hlim).2 (ρ / 2) (by positivity)] with i hi
    have hballi : Metric.ball b (2 * r i) ⊆ Ω :=
      (Metric.ball_subset_ball (by linarith : 2 * r i ≤ ρ)).trans hball
    apply (le_div_iff₀ hc).mpr
    have hh := h.radial_energy_le_regularizedDirichletEnergy_doubling_sub
      hd hΩ hΩb b (hr i) hballi
    convert hh using 1
    ring
  apply squeeze_zero' (Eventually.of_forall fun i =>
    mul_nonneg (Real.rpow_nonneg (hr i).le _) (integral_nonneg fun _ => sq_nonneg _)) hbound
  simpa only [zero_div] using hgap.div_const (3 / (d : ℝ))
end DeGiorgi
