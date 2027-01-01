/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceLocalization
/-! # Waiting windows from point convergence
Construct one admitted slab, positive waiting margin and finite Pstar localization
from the actual terminal and interior point convergence. No localization is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
  {C : Correspondence.{u, v} F A}
/-- Point convergence constructs a common source slab and positive waiting margin,
with eventual membership in one finite parabolic transport neighborhood. -/
theorem exists_waiting_parabolic_localization
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hi : ∀ o, (I o).OrdConnected)
    (hleft : ∀ t ∈ I none, ∃ s ∈ I none, s < t)
    {H : ℝ≥0} (hH : (F none).IsHConcentrated H)
    {T τ₀ : ℝ} (hT : ∀ o, IsGreatest (I o) T) (hτ₀ : 0 < τ₀)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ I (some k))
    (hincl : ∀ a b, Icc a b ⊆ I none → ∀ᶠ k in atTop, Icc a b ⊆ I (some k))
    (x : ∀ o, (F o).Slice ⟨T, (hT o).1⟩) (y : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => ⟨T, (hT o).1⟩) x ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    (ht : ((y none).time : ℝ) < T) :
    ∃ (a : ℝ) (R m δ : ℝ≥0), 0 < R ∧ 0 < δ ∧
      a < ((y none).time : ℝ) ∧ a ≤ T - m - 2 * δ ∧ (δ : ℝ) ≤ τ₀ ∧ a ≤ T - τ₀ ∧
      (∀ᶠ k in atTop, Icc a T ⊆ I (some k)) ∧
      ∀ᶠ k in atTop, ∃ hb : T - m ∈ I (some k),
        y (some k) ∈ (F (some k)).parabolicNeighborhood
          ⟨⟨T, (hT (some k)).1⟩, x (some k)⟩ R m 0 hb := by
  obtain ⟨b, hb, hbt⟩ := hleft (y none).time (y none).time.2
  obtain ⟨d, hd, hdb⟩ := hleft b hb
  let δ : ℝ≥0 := ⟨min τ₀ ((b-d)/2), (lt_min hτ₀ (half_pos (sub_pos.mpr hdb))).le⟩
  have hδ : 0 < δ := lt_min hτ₀ (half_pos (sub_pos.mpr hdb))
  have hδτ : (δ : ℝ) ≤ τ₀ := min_le_left _ _
  have hδgap : 2 * (δ : ℝ) ≤ b-d := by
    have h := min_le_right τ₀ ((b-d)/2)
    change 2 * min τ₀ ((b-d)/2) ≤ b-d
    linarith only [h]
  let m : ℝ≥0 := ⟨T-b, (sub_pos.mpr (hbt.trans ht)).le⟩
  have hbaseeq : T - (m : ℝ) = b := sub_sub_cancel _ _
  let a := min d (T-τ₀)
  have had : a ≤ d := min_le_left _ _
  have haτ : a ≤ T-τ₀ := min_le_right _ _
  have hab : a < b := had.trans_lt hdb
  have hslab : ∀ᶠ k in atTop, Icc a T ⊆ I (some k) := by
    filter_upwards [hincl d T ((hi none).out hd (hT none).1), hanchor] with k hk ha
    have haI : a ∈ I (some k) := by
      rcases le_total d (T-τ₀) with h | h
      · simpa only [a, min_eq_left h] using hk ⟨le_rfl, (hT none).2 hd⟩
      · simpa only [a, min_eq_right h] using ha
    exact (hi (some k)).out haI (hT (some k)).1
  let z : ∀ o, (F o).SpaceTime := fun o => ⟨⟨T, (hT o).1⟩, x o⟩
  have hz : C.PointConvergesWithin (fun o => (z o).time) (fun o => (z o).point) ∅ := hx
  have hbase : ((z none).time : ℝ) - m ∈ I none := by
    change T - m ∈ I none
    rw [hbaseeq]
    exact hb
  have hlower : ((z none).time : ℝ) - m < (y none).time := by
    change T - m < (y none).time
    rw [hbaseeq]
    exact hbt
  have hsource : ∀ᶠ k in atTop, ((z (some k)).time : ℝ) - m ∈ I (some k) :=
    hslab.mono fun k hk => by
      change T - m ∈ I (some k)
      rw [hbaseeq]
      exact hk ⟨hab.le, (hbt.trans ht).le⟩
  obtain ⟨R, hR, hmem⟩ := exists_eventually_mem_parabolicNeighborhood_of_pointConverges
    hC (hi none) hH z y hz hy m hbase hlower hsource
    (Eventually.of_forall fun k => (hT (some k)).2 (y (some k)).time.2)
  refine ⟨a, R, m, δ, hR, hδ, hab.trans hbt, ?_, hδτ, haτ, hslab, hmem⟩
  rw [hbaseeq]
  linarith only [had, hδgap]
end Bamler.MetricFlow.Correspondence
