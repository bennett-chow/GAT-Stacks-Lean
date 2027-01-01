/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-! The lower semicontinuous envelope of an extended nonnegative energy on a
pseudometric space. It is the greatest lower semicontinuous minorant, equals
the infimum of sequential liminf energies, and admits actual recovery sequences
at every point of finite relaxed energy. -/

noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

/-- The supremum of the energy infima over positive-radius neighborhoods. -/
def lowerSemicontinuousRelaxation (E : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), ⨅ y ∈ ball x r, E y

theorem lowerSemicontinuousRelaxation_le (E : X → ℝ≥0∞) (x : X) :
    lowerSemicontinuousRelaxation E x ≤ E x := by
  apply iSup_le
  intro r
  apply iSup_le
  intro hr
  exact iInf_le_of_le x (iInf_le _ (mem_ball_self hr))

theorem lowerSemicontinuous_lowerSemicontinuousRelaxation (E : X → ℝ≥0∞) :
    LowerSemicontinuous (lowerSemicontinuousRelaxation E) := by
  intro x c hc
  obtain ⟨r, hr, hcr⟩ : ∃ r > 0, c < ⨅ y ∈ ball x r, E y := by
    simpa only [lowerSemicontinuousRelaxation, lt_iSup_iff, exists_prop] using hc
  filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
  apply lt_of_lt_of_le hcr
  apply le_trans ?_ (le_iSup_of_le (r / 2) (le_iSup_of_le (half_pos hr) le_rfl))
  apply le_iInf
  intro z
  apply le_iInf
  intro hz
  have hzx : z ∈ ball x r := by
    simp only [mem_ball] at hy hz ⊢
    exact (dist_triangle z y x).trans_lt (by linarith)
  exact iInf_le_of_le z (iInf_le _ hzx)

theorem le_lowerSemicontinuousRelaxation {E F : X → ℝ≥0∞}
    (hF : LowerSemicontinuous F) (hFE : F ≤ E) : F ≤ lowerSemicontinuousRelaxation E := by
  intro x
  apply le_of_forall_lt
  intro c hc
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hF x d hd)
  have hbound : d ≤ ⨅ y ∈ ball x r, E y :=
    le_iInf fun y => le_iInf fun hy => (hball hy).le.trans (hFE y)
  change c < ⨆ (s : ℝ) (_ : 0 < s), ⨅ y ∈ ball x s, E y
  exact hcd.trans_le (hbound.trans (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))

theorem lowerSemicontinuousRelaxation_eq {E : X → ℝ≥0∞} (hE : LowerSemicontinuous E) :
    lowerSemicontinuousRelaxation E = E := by
  funext x
  exact le_antisymm (lowerSemicontinuousRelaxation_le E x)
    (le_lowerSemicontinuousRelaxation hE le_rfl x)

theorem lowerSemicontinuousRelaxation_mono {E F : X → ℝ≥0∞} (h : E ≤ F) :
    lowerSemicontinuousRelaxation E ≤ lowerSemicontinuousRelaxation F :=
  le_lowerSemicontinuousRelaxation (lowerSemicontinuous_lowerSemicontinuousRelaxation E)
    (fun x => (lowerSemicontinuousRelaxation_le E x).trans (h x))

theorem lowerSemicontinuousRelaxation_le_liminf (E : X → ℝ≥0∞)
    {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    lowerSemicontinuousRelaxation E x ≤ liminf (fun n => E (u n)) atTop := by
  have h := (lowerSemicontinuous_iff_le_liminf.mp
    (lowerSemicontinuous_lowerSemicontinuousRelaxation E)) x
  apply h.trans
  apply le_trans (hu.liminf_le_liminf_comp)
  exact liminf_le_liminf (Eventually.of_forall fun n => lowerSemicontinuousRelaxation_le E (u n))

theorem exists_tendsto_energy_eq_relaxation (E : X → ℝ≥0∞) (x : X)
    (hx : lowerSemicontinuousRelaxation E x ≠ ∞) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun n => E (u n)) atTop (𝓝 (lowerSemicontinuousRelaxation E x)) := by
  let a := lowerSemicontinuousRelaxation E x
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw (n : ℕ) : ∃ y ∈ ball x (r n), E y < a + ENNReal.ofReal (r n) := by
    have hi : (⨅ y ∈ ball x (r n), E y) ≤ a :=
      le_iSup_of_le (r n) (le_iSup_of_le (hr n) le_rfl)
    have hlt := hi.trans_lt (ENNReal.lt_add_right hx (ENNReal.ofReal_pos.mpr (hr n)).ne')
    simpa only [iInf_lt_iff, exists_prop] using hlt
  choose u hu hEu using hw
  have hulim : Tendsto u atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hu n).le) hr0
  have hElim : Tendsto (fun n => a + ENNReal.ofReal (r n)) atTop (𝓝 a) := by
    simpa only [ENNReal.ofReal_zero, add_zero, Function.comp_apply] using
      (tendsto_const_nhds.add (ENNReal.continuous_ofReal.tendsto 0 |>.comp hr0))
  refine ⟨u, hulim, ?_⟩
  apply tendsto_of_le_liminf_of_limsup_le (lowerSemicontinuousRelaxation_le_liminf E hulim)
  apply le_trans (limsup_le_limsup (Eventually.of_forall fun n => (hEu n).le))
  exact hElim.limsup_eq.le

theorem lowerSemicontinuousRelaxation_eq_iInf_liminf (E : X → ℝ≥0∞) (x : X) :
    lowerSemicontinuousRelaxation E x =
      ⨅ (u : ℕ → X) (_ : Tendsto u atTop (𝓝 x)), liminf (fun n => E (u n)) atTop := by
  apply le_antisymm
  · exact le_iInf fun u => le_iInf fun hu => lowerSemicontinuousRelaxation_le_liminf E hu
  · by_cases hx : lowerSemicontinuousRelaxation E x = ∞
    · rw [hx]; exact le_top
    · obtain ⟨u, hu, hEu⟩ := exists_tendsto_energy_eq_relaxation E x hx
      exact iInf_le_of_le u (iInf_le_of_le hu hEu.liminf_eq.le)
end Metric
