/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.TangentialEnergyBallLaw
import HarmonicMaps.Analysis.Sobolev.OuterBoundaryNullity
import HarmonicMaps.MeasureTheory.FiniteMeasureContinuitySets

/-!
# Propagating actual inner tangential-energy vanishing to the whole source

The actual measures, stationary maps and
radial error are retained; no limit-map convergence, homogeneity, boundary-nullity
or whole-domain tangential vanishing is supplied as a hypothesis.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A weak limit of actual tangential energy vanishes if the actual tangential
energy tends to zero on one positive inner ball and the actual radial error
tends to zero on the stationary source ball. The source-boundary contribution
is removed by the actual classical shell estimate. -/
theorem weakTangentialEnergyMeasure_limit_eq_zero_of_inner_vanishing
    {R s : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) (ball 0 R))
    (hstationary : ∀ i, IsDomainStationary (hus i))
    {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ))
    (L : Submodule ℝ E)
    (hν : Tendsto (fun i => weakTangentialEnergyMeasure (hus i) L) atTop (𝓝 ν))
    (hrad : Tendsto (fun i => ∫ x in ball (0 : E) R,
      ‖weakDifferential (hus i) x x‖ ^ 2) atTop (𝓝 0))
    (hinner : Tendsto (fun i => ∫ x in ball (0 : E) s,
      weakTangentialEnergyDensity (hus i) L x) atTop (𝓝 0)) :
    ν = 0 := by
  have hR : 0 < R := hs.trans_le hsR
  have hdom : (ν : Measure E) ≤ (μ : Measure E) :=
    FiniteMeasure.le_of_tendsto_of_le hν hμ
      (fun i => weakTangentialEnergyMeasure_le_weakEnergyMeasure (hus i) L)
  obtain ⟨q, hq, hqfront⟩ := exists_null_frontier_thickening
    (ν : Measure E) ({0} : Set E) hs
  rw [thickening_singleton] at hqfront
  have hqR : q ≤ R := hq.2.le.trans hsR
  have hqmass := FiniteMeasure.tendsto_measureReal_of_null_frontier hν hqfront
  have hqzero : Tendsto
      (fun i => (weakTangentialEnergyMeasure (hus i) L : Measure E).real (ball 0 q))
      atTop (𝓝 0) := by
    apply squeeze_zero (fun i => ENNReal.toReal_nonneg) _ hinner
    intro i
    change (weakTangentialEnergyMeasure (hus i) L : Measure E).real (ball 0 q) ≤ _
    rw [weakTangentialEnergyMeasure_real_of_subset (hus i) L
      measurableSet_ball (ball_subset_ball hqR)]
    apply setIntegral_mono_set
      ((integrable_weakTangentialEnergyDensity (hus i) L).mono_set (ball_subset_ball hsR))
      (Eventually.of_forall fun x => weakTangentialEnergyDensity_nonneg (hus i) L x)
      (Eventually.of_forall fun x hx => ball_subset_ball hq.2.le hx)
  have hqν : (ν : Measure E).real (ball 0 q) = 0 := tendsto_nhds_unique hqmass hqzero
  have hlaw := measureReal_ball_tangential_energy_limit_eq hus hstationary hμ L hν
    hrad hq.1 hqR le_rfl
  have hpow : 0 < (q / R) ^ ((d : ℝ) - 2) :=
    Real.rpow_pos_of_pos (div_pos hq.1 hR) _
  have hRreal : (ν : Measure E).real (ball 0 R) = 0 := by
    rw [hqν] at hlaw
    exact (mul_eq_zero.mp hlaw.symm).resolve_left hpow.ne'
  have hRzero : (ν : Measure E) (ball 0 R) = 0 := (measureReal_eq_zero_iff).mp hRreal
  have hμcomp : (μ : Measure E) (ball (0 : E) R)ᶜ = 0 :=
    measure_compl_ball_eq_zero_of_tendsto_weakEnergyMeasure hR hus hstationary hμ
      (by simpa only [sub_zero] using hrad)
  have hνcomp : (ν : Measure E) (ball (0 : E) R)ᶜ = 0 :=
    le_antisymm ((hdom _).trans_eq hμcomp) bot_le
  have huniv : (ν : Measure E) univ = 0 := by
    apply le_antisymm _ bot_le
    calc
      (ν : Measure E) univ = (ν : Measure E) (ball (0 : E) R ∪ (ball (0 : E) R)ᶜ) := by
        rw [union_compl_self]
      _ ≤ (ν : Measure E) (ball 0 R) + (ν : Measure E) (ball (0 : E) R)ᶜ :=
        measure_union_le _ _
      _ = 0 := by rw [hRzero, hνcomp, add_zero]
  apply FiniteMeasure.toMeasure_injective
  exact Measure.measure_univ_eq_zero.mp huniv

/-- Under the same actual hypotheses, tangential energy tends to zero on the
entire stationary source ball. This supplies the whole-domain input used by
local center-translation estimates. -/
theorem tendsto_integral_tangential_energy_zero_of_inner_vanishing
    {R s : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) (ball 0 R))
    (hstationary : ∀ i, IsDomainStationary (hus i))
    {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ))
    (L : Submodule ℝ E)
    (hν : Tendsto (fun i => weakTangentialEnergyMeasure (hus i) L) atTop (𝓝 ν))
    (hrad : Tendsto (fun i => ∫ x in ball (0 : E) R,
      ‖weakDifferential (hus i) x x‖ ^ 2) atTop (𝓝 0))
    (hinner : Tendsto (fun i => ∫ x in ball (0 : E) s,
      weakTangentialEnergyDensity (hus i) L x) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in ball (0 : E) R,
      weakTangentialEnergyDensity (hus i) L x) atTop (𝓝 0) := by
  have hz := weakTangentialEnergyMeasure_limit_eq_zero_of_inner_vanishing
    hs hsR hus hstationary hμ L hν hrad hinner
  have hm := (NNReal.continuous_coe.tendsto _).comp hν.mass
  simpa only [Function.comp_def, hz, FiniteMeasure.zero_mass, NNReal.coe_zero,
    show ∀ i, ((weakTangentialEnergyMeasure (hus i) L).mass : ℝ) =
      ∫ x in ball (0 : E) R, weakTangentialEnergyDensity (hus i) L x from
      fun i => weakTangentialEnergyMeasure_real_univ (hus i) L] using hm

end DeGiorgi
