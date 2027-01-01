/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linarith

/-! # Uniqueness of the time-affine squared distances from marked rows -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology
namespace BryantBlueprint

private theorem exists_mem_open_interval_conull {S : Set ℝ} (hS : volume (Iio 0 \ S) = 0)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) : (Ioo a b ∩ S).Nonempty := by
  by_contra! he
  have hnull : volume (Ioo a b) = 0 := by
    apply measure_mono_null _ hS
    intro t ht
    exact ⟨ht.2.trans_le hb, fun hm => (eq_empty_iff_forall_notMem.mp he) t ⟨ht, hm⟩⟩
  exact hab.not_ge (by simpa [Real.volume_Ioo] using hnull)

/-- Affine measurements that agree on a conull set near a strict-past
time have identical coefficients, including at exceptional times. -/
theorem eq_affine_coefficients_of_conull_germ {S : Set ℝ} (hS : volume (Iio 0 \ S) = 0)
    {t : ℝ} (ht : t < 0) {A B : ℝ × ℝ}
    (h : ∀ᶠ u in 𝓝 t, u ∈ S → A.1 * u + A.2 = B.1 * u + B.2) : A = B := by
  obtain ⟨a, b, ⟨ha, hb⟩, hU⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨x, hxa, hxS⟩ := exists_mem_open_interval_conull hS ha ht.le
  obtain ⟨y, hyb, hyS⟩ := exists_mem_open_interval_conull hS (lt_min hb ht) (min_le_right _ _)
  have hx := hU ⟨hxa.1, hxa.2.trans hb⟩ hxS
  have hy := hU ⟨ha.trans hyb.1, hyb.2.trans_le (min_le_left _ _)⟩ hyS
  have hm : (A.1 - B.1) * (x - y) = 0 := by linarith only [hx, hy]
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right
    (sub_ne_zero.mpr (hxa.2.trans hyb.1).ne))
  exact Prod.ext h₁ (by simpa only [h₁, add_right_inj] using hx)

/-- The coefficients of the marked-time germ are globally constant along
a preconnected time interval, even if no marking exists at a specified time. -/
theorem exists_common_affine_coefficients {J S : Set ℝ} (hJ : IsPreconnected J)
    (hneg : J ⊆ Iio 0) (hS : volume (Iio 0 \ S) = 0) (f : ℝ → ℝ)
    (hgerm : ∀ t ∈ J, ∃ A : ℝ × ℝ, ∀ᶠ u in 𝓝 t, u ∈ S → f u = A.1 * u + A.2) :
    ∃ A : ℝ × ℝ, ∀ t ∈ J, ∀ B : ℝ × ℝ,
      (∀ᶠ u in 𝓝 t, u ∈ S → f u = B.1 * u + B.2) → B = A := by
  classical
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ
  choose C hC using fun t : J => hgerm t t.2
  have unique (x : J) (B : ℝ × ℝ) (hb : ∀ᶠ u in 𝓝 (x : ℝ), u ∈ S → f u = B.1 * u + B.2) :
      B = C x := by
    apply eq_affine_coefficients_of_conull_germ hS (hneg x.2)
    filter_upwards [hb, hC x] with r hr hc hmem
    exact (hr hmem).symm.trans (hc hmem)
  have hc : IsLocallyConstant C := by
    apply ((IsLocallyConstant.tfae _).out 2 1).mp
    intro x
    have he := (hC x).eventually_nhds
    filter_upwards [continuous_subtype_val.continuousAt.tendsto he] with y hy
    exact (unique y (C x) hy).symm
  obtain ⟨A, hA⟩ := hc.exists_eq_const
  exact ⟨A, fun t ht B hb => (unique ⟨t, ht⟩ B hb).trans (congrFun hA ⟨t, ht⟩)⟩

end BryantBlueprint
