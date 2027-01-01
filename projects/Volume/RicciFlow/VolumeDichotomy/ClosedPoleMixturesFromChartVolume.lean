/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPoleMixtureLocalIntegrability

/-! # Joint integrability of the actual pole densities on a compact chart window -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology

namespace RicciFlow.VolumeDichotomy

/-- A positive continuous volume Jacobian converts the slice-mass bound into joint
spacetime integrability for any finite law of later poles. The lower bound for the
Jacobian is chosen once on the compact window and is independent of the pole. -/
theorem integrable_pole_mixture_of_weighted_chart_mass
    {P V : Type*} [MeasurableSpace P] [TopologicalSpace V] [T2Space V] [MeasurableSpace V]
    [OpensMeasurableSpace V] (poles : Measure P) [IsFiniteMeasure poles]
    (ν : Measure V) [SFinite ν] (u : P → ℝ × V → ℝ)
    (joint : Measurable (Function.uncurry u))
    {J : Set ℝ} {D : Set V} (time : IsCompact J) (space : IsCompact D)
    (w : ℝ × V → ℝ) (cont : ContinuousOn w (J ×ˢ D)) (pos : ∀ z ∈ J ×ˢ D, 0 < w z)
    (nonneg : ∀ p z, z ∈ J ×ˢ D → 0 ≤ u p z)
    (mass : ∀ᵐ p ∂poles, ∀ᵐ t ∂volume.restrict J,
      (ν.withDensity (fun y => ENNReal.ofReal (w (t, y) * u p (t, y)))) D ≤ 1)
    {K : Set (ℝ × V)} (inside : K ⊆ J ×ˢ D) :
    Integrable (Function.uncurry u) (poles.prod (((volume : Measure ℝ).prod ν).restrict K)) := by
  have floor : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ J ×ˢ D, a ≤ w z := by
    by_cases ne : (J ×ˢ D).Nonempty
    · obtain ⟨z,hz,minimum⟩ := (time.prod space).exists_isMinOn ne cont
      exact ⟨w z,pos z hz,fun _ hy => minimum hy⟩
    · exact ⟨1,zero_lt_one,fun z hz => (ne ⟨z,hz⟩).elim⟩
  obtain ⟨a,ha,lower⟩ := floor
  let c := ENNReal.ofReal a⁻¹
  apply integrable_pole_mixture_of_window_slice_mass poles ν u joint time.measure_lt_top
    inside (C := c) ENNReal.ofReal_lt_top
  filter_upwards [mass] with p hp
  filter_upwards [hp,ae_restrict_mem time.measurableSet] with t bound ht
  rw [withDensity_apply _ space.measurableSet] at bound
  calc
    _ ≤ ∫⁻ y in D, c * ENNReal.ofReal (w (t, y) * u p (t, y)) ∂ν := by
      apply setLIntegral_mono' space.measurableSet
      intro y hy
      have zero := nonneg p (t, y) ⟨ht,hy⟩
      rw [Real.enorm_of_nonneg zero,← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
      apply ENNReal.ofReal_mono
      have factor := (one_le_inv_mul₀ ha).mpr (lower (t, y) ⟨ht,hy⟩)
      simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right factor zero
    _ = c * ∫⁻ y in D, ENNReal.ofReal (w (t, y) * u p (t, y)) ∂ν :=
      lintegral_const_mul' c _ ENNReal.ofReal_ne_top
    _ ≤ c := (mul_le_mul le_rfl bound bot_le bot_le).trans_eq (mul_one c)

end RicciFlow.VolumeDichotomy
