/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Parabolic.Euclidean.Duhamel.Representation

/-! # Positive-age Euclidean heat representation

The actual heat equation in bounded continuous spatial jets gives the
convolution law on each positive-age slab. Endpoint continuity is in the
bounded-continuous-function norm. No condition is imposed at the singular
terminal age zero.
-/
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- Convolution representation from the Euclidean heat equation on a
strictly positive-age slab, by differentiating the backward semigroup. -/
theorem euclidean_heat_eq_heatScaled_of_bounded_jets
    {a b : ℝ} (hab : a < b)
    (u dtU : ℝ → BoundedContinuousFunction V ℝ)
    (du : ℝ → BoundedContinuousFunction V (V →L[ℝ] ℝ))
    (d2u : ℝ → BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] ℝ))
    (htime : ∀ r ∈ Ioo a b, HasDerivAt u (dtU r) r)
    (hspace : ∀ r ∈ Ioo a b, ∀ y, HasFDerivAt (u r : V → ℝ) (du r y) y)
    (hspace2 : ∀ r ∈ Ioo a b, ∀ y,
      HasFDerivAt (du r : V → V →L[ℝ] ℝ) (d2u r y) y)
    (hheat : ∀ r ∈ Ioo a b, dtU r = coreLap (d2u r))
    (ha : ContinuousAt u a) (hb : ContinuousAt u b) (x : V) :
    u b x = heatScaled (b - a) (u a) x := by
  let w : ℝ → ℝ := fun r => heatScaled (b - r) (u r) x
  have hd : ∀ r ∈ Ioo a b, HasDerivAt w 0 r := by
    intro r hr
    have h := heatScaled_sub_time_hasDerivAt hr.2 u dtU du d2u
      (htime r hr) (hspace r hr) (hspace2 r hr) x
    simpa only [hheat r hr, sub_self, w] using h
  have hl : Tendsto w (𝓝[>] a) (𝓝 (heatScaled (b - a) (u a) x)) := by
    apply tendsto_heatScaled_of_tendsto
    · exact (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    · exact ha.tendsto.mono_left nhdsWithin_le_nhds
  have hr : Tendsto w (𝓝[<] b) (𝓝 (u b x)) := by
    have hq : Tendsto (fun r : ℝ => b - r) (𝓝[<] b) (𝓝 (0 : ℝ)) := by
      have hc : Continuous (fun r : ℝ => b - r) := continuous_const.sub continuous_id
      simpa only [sub_self] using ((hc.tendsto b).mono_left nhdsWithin_le_nhds)
    have h := tendsto_heatScaled_of_tendsto hq
      (hb.tendsto.mono_left nhdsWithin_le_nhds) x
    simpa only [w, heatScaled_zero] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hd
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a b) hl hr
  simpa only [intervalIntegral.integral_zero, sub_eq_zero] using h.symm


omit [Nontrivial V] in
/-- The bounded-jet representation uses the literal Euclidean density
against ordinary volume, with the earlier spatial point in its true slot. -/
theorem heatScaled_eq_integral_kernel_mul
    {t : ℝ} (ht : 0 < t) (u : BoundedContinuousFunction V ℝ) (x : V) :
    heatScaled t u x = ∫ y, heatKernel t (x - y) * u y := by
  rw [← heatSup_scaled ht, heatSup, supKernel]
  have h := integral_sub_left_eq_self
    (fun y : V => heatKernel t (x - y) * u y) volume x
  simpa only [sub_sub_cancel, smul_eq_mul] using h

end RicciFlow.VolumeDichotomy.Closing
