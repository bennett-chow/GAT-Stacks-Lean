/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockTrial

/-! # A fixed-input limit for finite clocks -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The observation interval shrinks by ρ while the input
slopes increase by 1/ρ. No input endpoint moves. -/
def nativeDiscClockLimitContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (a l y : ι → ℝ) (f : ℝ → ℝ) (r b K C L d : ℝ),
    (∀ i, 0 < l i) → ContinuousAt f (r + b) →
    (∀ ρ ∈ Ioo (0 : ℝ) 1,
      let D := ∑ i, ρ * a i * (l i / ρ) * (d * Real.log (l i / ρ))
      (∑ i, ρ * a i * y i) + (1 - ρ) * L ≤ f (r + ρ * b) +
        (ρ * K + (1 - ρ) * C + ρ * b * (D + (1 - ρ)))) →
    (∑ i, a i * y i) ≤ f (r + b) + (K + b * ∑ i, a i * l i * (d * Real.log (l i)))

/-- Take a left limit separately at each spatial point.
No uniform control of the pole is required. -/
theorem native_disc_clock_limit : nativeDiscClockLimitContract := by
  intro ι _ a l y f r b K C L d hl hf ht
  let D := fun ρ : ℝ => ∑ i, ρ * a i * (l i / ρ) * (d * Real.log (l i / ρ))
  let U := fun ρ : ℝ => (∑ i, ρ * a i * y i) + (1 - ρ) * L
  let V := fun ρ : ℝ =>
    f (r + ρ * b) + (ρ * K + (1 - ρ) * C + ρ * b * (D ρ + (1 - ρ)))
  have hD : ContinuousAt D 1 := by
    unfold ContinuousAt D
    apply tendsto_finsetSum
    intro i _
    have hz : ContinuousAt (fun ρ : ℝ => l i / ρ) 1 :=
      continuousAt_const.div continuousAt_id one_ne_zero
    have hlog := hz.log (by simpa only [div_one] using (hl i).ne')
    exact (((continuousAt_id.mul (continuousAt_const (y := a i))).mul hz).mul
      ((continuousAt_const (y := d)).mul hlog)).tendsto
  have h₁ : ContinuousAt U 1 := by unfold U; fun_prop
  have h₂ : ContinuousAt V 1 := by
    have hc : ContinuousAt (fun ρ : ℝ => f (r + ρ * b)) 1 := by
      have h : ContinuousAt f (r + 1 * b) := by simpa using hf
      exact h.comp (f := fun ρ => r + ρ * b) (by fun_prop)
    exact hc.add (by fun_prop)
  have he : U 1 ≤ V 1 := by
    apply le_of_tendsto_of_tendsto (h₁.tendsto.mono_left nhdsWithin_le_nhds)
      (h₂.tendsto.mono_left nhdsWithin_le_nhds) (b := 𝓝[<] (1 : ℝ))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ using ht ρ hρ
  simpa only [U, V, D, one_mul, div_one, sub_self, zero_mul, add_zero] using he

end DifferentialGeometry.PDE.RicciFlow
end
