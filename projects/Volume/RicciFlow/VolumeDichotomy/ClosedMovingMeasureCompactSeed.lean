/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatSeedFromCompactMass
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Varying compact tests against the same moving probability measures -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Uniform changes of a seed change its integral by the same amount against
any probability measure, even when both the embedding and measure vary. -/
theorem closedKernel_varying_seed_integral_of_uniform_error
    {X Y : Type*} [MeasurableSpace Y] (e : ℕ → X → Y) (he : ∀ i, Injective (e i))
    (ν : ℕ → Measure Y) (ψ : ℕ → X → ℝ) (v : X → ℝ) (L : ℝ)
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i))
    (ip : ∀ᶠ i in atTop, Integrable ((e i).extend (ψ i) 0) (ν i))
    (iv : ∀ᶠ i in atTop, Integrable ((e i).extend v 0) (ν i))
    (close : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, |ψ i x - v x| ≤ ε)
    (fixed : Tendsto (fun i => ∫ y, (e i).extend v 0 y ∂ν i) atTop (𝓝 L)) :
    Tendsto (fun i => ∫ y, (e i).extend (ψ i) 0 y ∂ν i) atTop (𝓝 L) := by
  have error : Tendsto (fun i => (∫ y, (e i).extend (ψ i) 0 y ∂ν i) -
      ∫ y, (e i).extend v 0 y ∂ν i) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [prob,ip,iv,close (ε / 2) (half_pos pos)] with i hp hpi hvi hc
    let : IsProbabilityMeasure (ν i) := hp
    have bound : ∀ y, ‖(e i).extend (ψ i) 0 y - (e i).extend v 0 y‖ ≤ ε / 2 := by
      intro y
      by_cases hit : y ∈ range (e i)
      · obtain ⟨x,rfl⟩ := hit
        simpa only [(he i).extend_apply,Real.norm_eq_abs] using hc x
      · simp only [extend_apply' _ (0 : Y → ℝ) _ hit,Pi.zero_apply,sub_self,norm_zero]
        exact (half_pos pos).le
    have b := norm_integral_le_of_norm_le_const (μ := ν i) (.of_forall bound)
    rw [integral_sub hpi hvi] at b
    have small : ‖(∫ y, (e i).extend (ψ i) 0 y ∂ν i) -
        ∫ y, (e i).extend v 0 y ∂ν i‖ ≤ ε / 2 := by simpa using b
    simpa only [dist_zero_right,Real.norm_eq_abs] using small.trans_lt (half_lt_self pos)
  have total := error.add fixed
  simpa only [zero_add,sub_add_cancel] using total

/-- Local uniform convergence on a common compact support gives the global
uniform error needed for moving probability measures. -/
theorem closedSeed_uniform_error_of_compact_support
    {X : Type*} [TopologicalSpace X] (ψ : ℕ → X → ℝ) (v : X → ℝ)
    {C : Set X} (compact : IsCompact C)
    (cv : TendstoLocallyUniformly ψ v atTop)
    (off : ∀ᶠ i in atTop, ∀ x ∉ C, ψ i x = 0) (voff : ∀ x ∉ C, v x = 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, |ψ i x - v x| ≤ ε := by
  have uniform := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact).mp
    cv.tendstoLocallyUniformlyOn
  intro ε pos
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp uniform) ε pos,off] with i hi ho
  intro x
  by_cases hx : x ∈ C
  · exact le_of_lt (by simpa only [Real.dist_eq,abs_sub_comm] using hi x hx)
  · rw [ho x hx,voff x hx,sub_self,abs_zero]
    exact pos.le

end RicciFlow.VolumeDichotomy
