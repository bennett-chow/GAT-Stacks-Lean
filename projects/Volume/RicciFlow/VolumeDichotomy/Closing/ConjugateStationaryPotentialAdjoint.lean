/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialCutoff
import RicciFlow.VolumeDichotomy.ClosedSpatialCutoffAdjointLimit
import RicciFlow.VolumeDichotomy.IshiiAdjointLimit

/-! # Vanishing cutoff pairing for the full smooth-potential adjoint -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing

/-- The zeroth-order term is retained in the literal adjoint. The singular-set
cutoff cost is exactly the same spatial second-jet cost as for the heat operator. -/
theorem spatial_cutoff_full_potential_adjoint_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {Ω : Set (ℝ × E)} (op : IsOpen Ω)
    {A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {β : ℝ × E → Fin (Module.finrank ℝ E) → ℝ} {c : ℝ × E → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (sc : ContDiffOn ℝ ∞ c Ω)
    {φ u : ℝ × E → ℝ} (sφ : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (sub : tsupport φ ⊆ Ω)
    (meas : AEStronglyMeasurable u ((volume : Measure ℝ).prod ν))
    (bounded : ∃ B, ∀ z ∈ tsupport φ, ‖u z‖ ≤ B)
    {h : ℕ → E → ℝ} (sh : ∀ n, ContDiff ℝ ∞ (h n))
    (jets : ∀ v w : E,
      let cost n x := ‖h n x‖ + ‖fderiv ℝ (h n) x v‖ +
        ‖fderiv ℝ (fderiv ℝ (h n)) x v w‖
      (∀ᶠ n in atTop, Integrable (cost n) ν) ∧
        Tendsto (fun n => ∫ x, cost n x ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, u z *
      (positiveSourceIshiiEuclideanAdjoint A β (fun y => φ y * h n y.2) z +
        c z * (φ z * h n z.2)) ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0) := by
  let μ := (volume : Measure ℝ).prod ν
  let ψ (n : ℕ) := fun z : ℝ × E => φ z * h n z.2
  let adj (n : ℕ) := positiveSourceIshiiEuclideanAdjoint A β (ψ n)
  have sp n : ContDiff ℝ ∞ (ψ n) := sφ.mul ((sh n).comp contDiff_snd)
  have subp n : tsupport (ψ n) ⊆ tsupport φ := tsupport_mul_subset_left
  have ia n : Integrable (fun z => u z * adj n z) μ := by
    have ca := continuous_ishiiEuclideanAdjoint_test op
      (fun i j => (sA i j).of_le (by simp)) (fun i => (sB i).of_le (by simp))
      ((sp n).of_le (by simp)) ((subp n).trans sub)
    have sa : tsupport (adj n) ⊆ tsupport φ :=
      (ishiiEuclideanAdjoint_test_support A β (ψ n)).trans (subp n)
    have ka := compact.isCompact.of_isClosed_subset (isClosed_tsupport _) sa
    obtain ⟨B,bd⟩ := bounded
    have iu : IntegrableOn u (tsupport (adj n)) μ :=
      (integrableOn_const (μ := μ) ka.measure_lt_top.ne (C := B)).mono'
        (meas.mono_measure Measure.restrict_le_self)
        (ae_restrict_of_forall_mem ka.measurableSet (fun z hz => bd z (sa hz)))
    have ip := iu.mul_continuousOn ca.continuousOn ka
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero ip
    intro z hz
    change u z * adj n z = 0
    rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  have hh : (∀ᶠ n in atTop, Integrable (fun x => ‖h n x‖) ν) ∧
      Tendsto (fun n => ∫ x, ‖h n x‖ ∂ν) atTop (𝓝 0) := by
    simpa only [ContinuousLinearMap.map_zero, norm_zero, add_zero] using jets 0 0
  have pot := spatial_cutoff_potential_pairing_tendsto_zero op sc sφ compact sub meas bounded
    (fun n => (sh n).continuous.measurable) hh.1 hh.2
  have heat := spatial_cutoff_adjoint_pairing_tendsto_zero op sA sB sφ compact sub meas
    bounded sh jets
  have eq : (fun n => ∫ z, u z * (adj n z + c z * ψ n z) ∂μ) =ᶠ[atTop]
      fun n => (∫ z, u z * adj n z ∂μ) + ∫ z, u z * c z * ψ n z ∂μ := by
    filter_upwards [pot.1] with n hn
    simpa only [mul_add,mul_assoc] using integral_add (ia n) hn
  exact (tendsto_congr' eq).mpr (by simpa only [add_zero] using heat.add pot.2)

end RicciFlow.VolumeDichotomy.Closing
