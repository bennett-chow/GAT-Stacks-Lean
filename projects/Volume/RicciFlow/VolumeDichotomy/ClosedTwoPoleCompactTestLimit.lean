/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedKernelSpatialRadiusCutoff
import RicciFlow.VolumeDichotomy.ClosedSliceFullMassHeatComparison

/-! # Removing compact test approximations in the actual two-pole heat estimate -/

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
namespace RicciFlow.VolumeDichotomy

/-- Zero-extension heat integrals converge when the uniformly bounded compact
tests agree eventually with the seed almost everywhere on the earlier chart. -/
theorem closedSlice_integrals_of_bounded_extended_tests
    {U X : Type*} [MeasurableSpace U] [MeasurableSpace X] (e : U → X) (he : MeasurableEmbedding e)
    (μ : Measure X) [IsFiniteMeasure μ] (v : U → ℝ) (u : ℕ → U → ℝ)
    (meas : ∀ i, Measurable (u i)) (B : ℝ) (bound : ∀ i z, |u i z| ≤ B)
    (plateau : ∀ᵐ z ∂μ.comap e, ∀ᶠ i in atTop, u i z = v z) :
    Tendsto (fun i => ∫ x, e.extend (u i) 0 x ∂μ) atTop (𝓝 (∫ x, e.extend v 0 x ∂μ)) := by
  have pull (f : U → ℝ) : (∫ x, e.extend f 0 x ∂μ) = ∫ z, f z ∂μ.comap e := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := range e)
      (fun x hx => extend_apply' f (0 : X → ℝ) x hx),← he.map_comap μ,he.integral_map]
    exact integral_congr_ae (.of_forall fun z => he.injective.extend_apply f 0 z)
  simp only [pull]
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun i => (meas i).aestronglyMeasurable) (integrable_const B)
  · exact fun i => .of_forall fun z => (Real.norm_eq_abs _).trans_le (bound i z)
  · exact plateau.mono fun _ same => tendsto_const_nhds.congr' (same.mono fun _ h => h.symm)

/-- One physical comparison constant at each radius above the pole distance
suffices. Sending the ordinary excess to zero first, then the comparison radius
down to the actual distance, gives the exact spatial Lipschitz constant. -/
theorem closedSlice_two_pole_heat_bound_of_compact_approximation
    (d : ℝ) (hd : 0 ≤ d) (a b L : ℝ) (u v slope err : ℕ → ℝ)
    (left : Tendsto u atTop (𝓝 a)) (right : Tendsto v atTop (𝓝 b))
    (lip : Tendsto slope atTop (𝓝 L)) (small : Tendsto err atTop (𝓝 0))
    (compare : ∀ r : ℝ≥0, d < r → ∃ C : ℝ, ∀ᶠ i in atTop,
      |u i - v i| ≤ (slope i + C * err i) * r) : |a - b| ≤ L * d := by
  have approx (r : ℝ≥0) (hr : d < r) : |a - b| ≤ L * r := by
    obtain ⟨C,bound⟩ := compare r hr
    have rhs := (lip.add (small.const_mul C)).mul (show
      Tendsto (fun _ : ℕ => (r : ℝ)) atTop (𝓝 (r : ℝ)) from tendsto_const_nhds)
    rw [mul_zero,add_zero] at rhs
    exact le_of_tendsto_of_tendsto (left.sub right).abs rhs bound
  have lim : Tendsto (fun r : ℝ => L * r) (𝓝[>] d) (𝓝 (L * d)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (s := Ioi d) (a := d)] with r hr
  exact approx ⟨r,hd.trans hr.le⟩ hr

end RicciFlow.VolumeDichotomy
