/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-! # Detecting the energy on a single open set

When the test Laplacians have zero integrals, a lower bound by the energy
on each high superlevel of the pole suffices. No global integrability of
the energy and no bound on the gradient of the pole enter the proof.
-/

open Set MeasureTheory Filter
open scoped Topology

namespace MMPCheck

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- The application takes F = exp(q) |∇q|² and L = Δρ(exp(q) + εP + 2).
Any open set on which P is bounded below is eventually contained in
the region εP ≥ -1 for all sufficiently small positive ε. -/
theorem scalar_energy_zero {F P : X → ℝ} {C : ℝ}
    (hF : Continuous F) (hP : Continuous P) (hn : ∀ x, 0 ≤ F x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ L : X → ℝ, Integrable L μ ∧ (∫ y, L y ∂μ) = 0 ∧
      (∀ y, 0 ≤ L y + ε * C) ∧ (∀ y, -1 ≤ ε * P y → F y ≤ L y + ε * C)) :
    ∀ x, F x = 0 := by
  intro x
  refine le_antisymm ?_ (hn x)
  by_contra! hx
  let U := {y | F x / 2 < F y} ∩ {y | P x - 1 < P y}
  have hu : IsOpen U := (isOpen_lt continuous_const hF).inter (isOpen_lt continuous_const hP)
  have hmem : x ∈ U := ⟨half_lt_self hx, sub_lt_self (P x) zero_lt_one⟩
  have hpos : 0 < μ.real U :=
    ENNReal.toReal_pos (hu.measure_pos μ ⟨x, hmem⟩).ne' (measure_lt_top μ U).ne
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, -1 < ε * (P x - 1) :=
    (ht.mul_const (P x - 1)).eventually (lt_mem_nhds (by simp))
  have hlim : Tendsto (fun ε : ℝ => μ.real univ * (ε * C)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (ht.mul_const C).const_mul (μ.real univ)
  apply (mul_pos hpos (half_pos hx)).not_ge
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, hb] with ε hε hb'
  have he : 0 < ε := hε
  obtain ⟨L, hi, hz, hl, hf⟩ := h ε he
  have hconst : Integrable (fun _ : X => F x / 2) μ := integrable_const _
  have hle : (U.indicator (fun _ => F x / 2)) ≤ fun y => L y + ε * C := by
    intro y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
      exact hy.1.le.trans (hf _ (hb'.le.trans (mul_le_mul_of_nonneg_left hy.2.le he.le)))
    · rw [indicator_of_notMem hy]
      exact hl y
  have hm := integral_mono (hconst.indicator hu.measurableSet) (hi.add (integrable_const _)) hle
  simpa only [integral_indicator_const _ hu.measurableSet, Pi.add_apply,
    integral_add hi (integrable_const (ε * C)), integral_const, hz, zero_add, smul_eq_mul] using hm

end MMPCheck
