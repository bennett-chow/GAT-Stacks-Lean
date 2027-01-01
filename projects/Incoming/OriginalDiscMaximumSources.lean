/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMaximum
import OriginalDiscPowerSources

/-! # Removing the auxiliary penalty and recovering the metric -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- A fixed weight bounds all the area defects once such local
maxima are excluded. Only pointwise small discs are needed for
the directional estimate in a projected chart. -/
def nativeDiscDefectContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ProperSpace E]
    (R : X → ℝ) (V : ℝ → X → E → ℝ) (u : ℝ → X → ℝ) (m : ℕ) (K A b M : ℝ),
    nativeDiscFamily R V u m K A b M →
    (∀ ε ∈ Ioc (0 : ℝ) 1, let Q := nativeDiscValue V u m K A ε
      ∀ t ∈ Ioc 0 b, ∀ x v, ‖v‖ < R x → IsLocalMax (Q t) (x, v) →
        IsLocalMaxOn (fun s => Q s (x, v)) (Iic t) t → Q t (x, v) ≤ 0) →
    ∀ t ∈ Ioc 0 b, ∀ x, let B := Real.exp (nativeDiscLogWeight u K m A t x)
      (∀ v, ‖v‖ ≤ R x → V t x v ≤ B * ‖v‖ ^ 2) ∧
      ∀ (f : E → ℝ) (y : E), ContDiffAt ℝ 2 f y →
        (∀ᶠ v in 𝓝 (0 : E), V t x v = nativeDiscMean (fun z : ℂ => f (y + z • v)) - f y) →
        ∀ w, nativeDiscLevi f y w ≤ 4 * B * ‖w‖ ^ 2

private theorem remove_epsilon (a b c : ℝ)
    (h : ∀ ε ∈ Ioc (0 : ℝ) 1, a - b - ε * c ≤ 0) : a ≤ b := by
  have ht : Tendsto (fun ε : ℝ => a - b - ε * c) (𝓝[>] 0) (𝓝 (a - b)) := by
    simpa using! (show Continuous (fun ε : ℝ => a - b - ε * c) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  apply sub_nonpos.mp
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε he hε
  exact h ε ⟨he, le_of_lt hε⟩

/-- First remove the auxiliary penalty with all other constants
fixed. Then take arbitrarily small vectors at a single center. -/
theorem native_disc_defect : nativeDiscDefectContract := by
  intro X E _ _ _ _ _ R V u m K A b M hf hex t ht x B
  have h (v : E) (hv : ‖v‖ ≤ R x) : V t x v ≤ B * ‖v‖ ^ 2 := by
    apply remove_epsilon _ _ (u t x)
    intro ε he
    by_contra! hp
    obtain ⟨s, hs, y, w, hw, hq, hm, htime⟩ :=
      native_disc_maximum R V u m K A b M ε hf he.1 ⟨t, ht, x, v, hv, hp⟩
    exact hq.not_ge (hex ε he s hs y w hw hm htime)
  refine ⟨h, ?_⟩
  intro f y hc he
  have hr : 0 < R x := (hf.2.2.2.2.1 x).1
  apply native_disc_recovery f y B hc
  filter_upwards [he, ball_mem_nhds (0 : E) hr] with v hv hball
  rw [← hv]
  exact h v (le_of_lt (mem_ball_zero_iff.mp hball))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_defect))

end DifferentialGeometry.PDE.RicciFlow
end
