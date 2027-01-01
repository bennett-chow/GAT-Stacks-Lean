/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryClassicalEquation
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialCubic
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialExtension

/-! # Smooth conjugate densities for every slice of a stationary chart -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped Topology ENNReal ContDiff
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev I := Fin (Module.finrank ℝ V)

/-- The spatial deletion has zero volume at each fixed time, even when that time is
exceptional for a spacetime almost-everywhere statement. -/
theorem closure_null_of_cubic_spatial_tubes {S : Set V} {C R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3) :
    volume (closure S) = 0 := by
  have less (r : ℝ) (hr : 0 < r) : volume (closure S) ≤ volume (thickening r S) :=
    measure_mono (closure_subset_thickening hr S)
  have finite := (less _ (half_pos hR)).trans_lt ((tube _ (half_pos hR) (half_lt_self hR)).1)
  apply (ENNReal.toReal_eq_toReal_iff' finite.ne ENNReal.zero_ne_top).mp
  apply le_antisymm _ ENNReal.toReal_nonneg
  have lim : Tendsto (fun r : ℝ => C*r^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.pow 3).const_mul C :
      Tendsto (fun r : ℝ => C * r^3) (𝓝 0) (𝓝 (C*0^3))).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr hsmall
  exact (ENNReal.toReal_mono (tube r hr hsmall).1.ne (less r hr)).trans (tube r hr hsmall).2

/-- A bounded classical solution on the regular complement has a smooth representative
for the measure on every time slice. The chart time is backward age for a conjugate
kernel. The scalar potential in the operator is retained. At no stage must the
original density have a continuous value on the singular set. -/
theorem smooth_slice_density_of_classical_equation_off_cubic_set
    {Ω : Set (ℝ × V)} (op : IsOpen Ω) {S : Set V}
    {C R : ℝ} (hR : 0 < R) (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {A : ℝ × V → Matrix I I ℝ} {β : ℝ × V → I → ℝ} {c u : ℝ × V → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω) (pos : ∀ z ∈ Ω, (A z).PosDef)
    (meas : letI : MeasurableSpace V := borel V
      AEStronglyMeasurable u ((volume : Measure ℝ).prod (modelHaar (E := V))))
    (bounded : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ z ∈ K, ‖u z‖ ≤ B)
    (sm : ContDiffOn ℝ ∞ u (Ω \ (Prod.snd ⁻¹' closure S)))
    (eqn : ∀ z ∈ Ω \ (Prod.snd ⁻¹' closure S),
      -(∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ u) z
        (0, chartModelBasis V i) (0, chartModelBasis V j)) +
      (∑ i, β z i * fderiv ℝ u z (0, chartModelBasis V i)) +
      fderiv ℝ u z (1,0) + c z * u z = 0)
    (p : ℝ × V) (hp : p ∈ Ω) :
    ∃ (W : Set (ℝ × V)) (w : ℝ × V → ℝ), IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧
      ContDiffOn ℝ ∞ w W ∧ EqOn u w (W \ (Prod.snd ⁻¹' closure S)) ∧
      ∀ (t : ℝ) (m : Measure V), m ≪ volume →
        let a := m.restrict (Prod.mk t ⁻¹' W)
        a.withDensity (fun x => ENNReal.ofReal (u (t,x))) =
          a.withDensity (fun x => ENNReal.ofReal (w (t,x))) := by
  have bad : IsOpen (Ω \ (Prod.snd ⁻¹' closure S)) := op.sdiff
    (isClosed_closure.preimage continuous_snd)
  have weak := Closing.stationaryPotentialDistributionalEquation_of_classical bad
    (fun i j => (sA i j).mono sdiff_subset) (fun i => (sB i).mono sdiff_subset)
    (sc.mono sdiff_subset) sm eqn
  have whole := Closing.stationaryPotentialDistributionalEquation_of_cubic_spatial_tubes
    op hR tube sA sB sc meas bounded weak
  obtain ⟨W,w,wo,wp,sub,sw,_,agree⟩ :=
    Closing.exists_smooth_potential_extension_on_regular_complement
      op isClosed_closure sA sB sc pos whole sm.continuousOn p hp
  refine ⟨W,w,wo,wp,sub,sw,agree,?_⟩
  intro t m ac a
  apply withDensity_congr_ae
  have conull : ∀ᵐ x ∂m, x ∉ closure S := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using
      ac (closure_null_of_cubic_spatial_tubes hR tube)
  have openSlice := wo.preimage (continuous_const.prodMk continuous_id : Continuous (Prod.mk t))
  filter_upwards [ae_restrict_mem openSlice.measurableSet,conull.filter_mono
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le] with y hy ok
  exact congrArg ENNReal.ofReal (agree ⟨hy,ok⟩)

end RicciFlow.VolumeDichotomy
