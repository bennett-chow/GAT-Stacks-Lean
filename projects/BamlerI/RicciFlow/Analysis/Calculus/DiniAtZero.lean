/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Uniform small-parameter limits of monotone nonpositive functions

Dini's theorem is applied to one decreasing sequence of positive parameters.
Monotonicity then fills every sufficiently small positive parameter.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace RicciFlow.Analysis
/-- A pointwise zero limit of continuous, nonpositive functions that are
antitone in a positive parameter is uniform on a compact target set. -/
theorem tendstoUniformlyOn_zero_of_antitoneOn_nonpos
    {X : Type*} [TopologicalSpace X] {S : Set X} {F : ℝ → X → ℝ} {δ : ℝ}
    (hS : IsCompact S) (hδ : 0 < δ)
    (hc : ∀ τ ∈ Ioc (0 : ℝ) δ, ContinuousOn (F τ) S)
    (hm : ∀ x ∈ S, AntitoneOn (fun τ => F τ x) (Ioc (0 : ℝ) δ))
    (hneg : ∀ τ ∈ Ioc (0 : ℝ) δ, ∀ x ∈ S, F τ x ≤ 0)
    (hlim : ∀ x ∈ S, Tendsto (fun τ => F τ x) (𝓝[Ioc (0 : ℝ) δ] 0) (𝓝 0)) :
    TendstoUniformlyOn F (fun _ => 0) (𝓝[Ioc (0 : ℝ) δ] 0) S := by
  let τ : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1)
  have hτ (n : ℕ) : τ n ∈ Ioc (0 : ℝ) δ := by
    refine ⟨by dsimp only [τ]; positivity, ?_⟩
    exact div_le_self hδ.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hτm : Antitone τ := by
    intro m n hmn
    exact div_le_div_of_nonneg_left hδ.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hτl : Tendsto τ atTop (𝓝[Ioc (0 : ℝ) δ] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall hτ⟩
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    simpa only [mul_zero, mul_one_div, τ] using hh
  have hu : TendstoUniformlyOn (fun n x => F (τ n) x) (fun _ => 0) atTop S :=
    Monotone.tendstoUniformlyOn_of_forall_tendsto hS (fun n => hc (τ n) (hτ n))
      (fun x hx m n hmn => hm x hx (hτ n) (hτ m) (hτm hmn))
      continuousOn_const (fun x hx => (hlim x hx).comp hτl)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hu e he).exists
  have hsmall : ∀ᶠ r in 𝓝[Ioc (0 : ℝ) δ] 0, r < τ N :=
    nhdsWithin_le_nhds (Iio_mem_nhds (hτ N).1)
  filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hsmall x hx
  have hm' := hm x hx hr (hτ N) hsmall.le
  have hn := hneg r hr x hx
  have hN' := hN x hx
  simp only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos (hneg (τ N) (hτ N) x hx)] at hN'
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos hn]
  linarith
end RicciFlow.Analysis
