/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.EulerTransport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.JetBounds

/-! # Exponentially weighted errors on an exterior

Compact-side values of a coordinate extension play no role. Both polynomial
multipliers and losses of a fixed positive fraction of the weight are allowed.
-/

noncomputable section
open Filter Function Metric MeasureTheory Set
open scoped Topology ContDiff

namespace BryantBlueprint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

local notation "L∞" => comap (norm : E → ℝ) atTop

/-- Weighted absolute integrability for some positive exponent on some exterior.
No choice of extension below that radius is part of the statement. -/
def WeightedShell (μ : Measure E) (u : E → ℝ) : Prop :=
  ∃ b > 0, ∃ S : ℝ, IntegrableOn (fun x => Real.exp (b * ‖x‖) * |u x|) {x | S < ‖x‖} μ

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A conclusion which holds eventually past a radius may be used throughout a
larger fixed exterior. -/
theorem eventually_on_exterior {P : E → Prop} (h : ∀ᶠ x in L∞, P x) :
    ∃ S : ℝ, ∀ x, S < ‖x‖ → P x := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact ⟨S, fun x hx => hS ‖x‖ hx.le x rfl⟩

omit [NormedSpace ℝ E] in
/-- Typical consequence of polynomial component estimates on a smooth end. -/
theorem WeightedShell.of_polynomial_bound {u v : E → ℝ} (hu : WeightedShell μ u)
    (hv : ∀ᶠ x in L∞, ContinuousAt v x) {C : ℝ} (hC : 0 ≤ C) (m : ℕ)
    (h : ∀ᶠ x in L∞, |v x| ≤ C * ‖x‖ ^ m * |u x|) : WeightedShell μ v := by
  obtain ⟨b, hb, S, hI⟩ := hu
  obtain ⟨T, hT⟩ := eventually_on_exterior (hv.and h)
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp ((isLittleO_pow_exp_pos_mul_atTop m (half_pos hb)).bound
    zero_lt_one)
  let R := max (max S T) Q
  let V := {x : E | R < ‖x‖}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hsub : V ⊆ {x : E | S < ‖x‖} := fun _ hy =>
    ((le_max_left S T).trans (le_max_left ..)).trans_lt hy
  have hT' {x : E} (hx : x ∈ V) := hT x (((le_max_right S T).trans (le_max_left ..)).trans_lt hx)
  refine ⟨b / 2, half_pos hb, R, ?_⟩
  apply ((hI.mono_set hsub).const_mul C).mono'
  · apply ContinuousOn.aestronglyMeasurable _ hV.measurableSet
    intro x hx
    exact (((continuous_const.mul continuous_norm).rexp.continuousAt).mul
      (hT' hx).1.abs).continuousWithinAt
  filter_upwards [ae_restrict_mem (μ := μ) hV.measurableSet] with x hx
  have hp := hQ ‖x‖ ((le_max_right _ _).trans (le_of_lt hx))
  change ‖‖x‖ ^ m‖ ≤ 1 * ‖Real.exp (b / 2 * ‖x‖)‖ at hp
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m), one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hp
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
  change _ ≤ C * (Real.exp (b * ‖x‖) * |u x|)
  calc
    _ ≤ Real.exp (b / 2 * ‖x‖) * (C * Real.exp (b / 2 * ‖x‖) * |u x|) := by
      gcongr
      exact (hT' hx).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp hC) (abs_nonneg _))
    _ = _ := by
      rw [show b * ‖x‖ = b / 2 * ‖x‖ + b / 2 * ‖x‖ by ring, Real.exp_add]
      ring

omit [NormedSpace ℝ E] in
/-- Restricting an error to a core cutoff gives a globally integrable weighted
function which agrees with the original error everywhere sufficiently far out. -/
theorem WeightedShell.exists_global_representative {u : E → ℝ} (h : WeightedShell μ u) :
    ∃ b > 0, ∃ u' : E → ℝ, u' =ᶠ[L∞] u ∧ Integrable (fun x => Real.exp (b * ‖x‖) * |u' x|) μ := by
  obtain ⟨b, hb, S, hI⟩ := h
  let V := {x : E | S < ‖x‖}
  have hV : MeasurableSet V := (isOpen_lt continuous_const continuous_norm).measurableSet
  refine ⟨b, hb, V.indicator u, ?_, ?_⟩
  · filter_upwards [tendsto_comap.eventually_gt_atTop S] with x hx
    exact indicator_of_mem (show x ∈ V from hx) _
  · have he : (fun x => Real.exp (b * ‖x‖) * |V.indicator u x|) =
        V.indicator (fun x => Real.exp (b * ‖x‖) * |u x|) := by
      funext x
      by_cases hx : x ∈ V <;> simp [hx]
    rw [he, integrable_indicator_iff hV]
    exact hI

end BryantBlueprint
