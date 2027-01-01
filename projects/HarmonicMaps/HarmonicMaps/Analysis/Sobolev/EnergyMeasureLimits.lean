/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyMeasure
import HarmonicMaps.Analysis.Sobolev.MovingSpatialEnergy
import HarmonicMaps.MeasureTheory.LipschitzTests

/-!
# Radial symmetry of weak energy-measure limits

Vanishing radial derivative energy passes to homogeneity of the total limit
energy measure. This does not assume a limit map is stationary, or exclude
concentration of energy. The theorem is local on the common bounded domain.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents` (3) and
`c:radial_weighted_estimate`, snapshot `received-2026-10-23`.
-/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- If radial derivative energy vanishes along stationary maps whose finite energy
measures converge weakly, their limit obeys the local homogeneous test identity.
Total-energy control follows from weak measure convergence itself. -/
theorem energyMeasure_limit_radial_invariance_of_lipschitz
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {us : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hball : Metric.ball (0 : E) 2 ⊆ Ω)
    {μ : FiniteMeasure E} (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) l (𝓝 μ))
    (hrad : Tendsto (fun i => ∫ y in Ω, ‖weakDifferential (hus i) y y‖ ^ 2) l (𝓝 0))
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a : E) (ha : ‖a‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ y, φ (y - a) ∂(μ : Measure E)) =
      r ^ (2 - (d : ℝ)) * ∫ y, φ (r⁻¹ • (y - r • a)) ∂(μ : Measure E) := by
  have hC : ∀ᵐ y : E ∂volume, ‖gradient φ y‖ ≤ C := by
    apply Eventually.of_forall
    intro y
    unfold gradient
    rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hφ
  have he := (Real.continuous_sqrt.tendsto _).comp
    (tendsto_integral_weakEnergyDensity hus hμ)
  have hk : Tendsto (fun i => Real.sqrt (∫ y in Ω,
      ‖weakDifferential (hus i) y y‖ ^ 2)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using! (Real.continuous_sqrt.tendsto 0).comp hrad
  have hz := squeeze_zero_norm (fun i =>
    (hs i).norm_spatialWeightedDirichletEnergy_sub_smul_center_le
      hΩ hΩb hball hφ hφc hφs hC a ha hr hr1)
    (by simpa only [mul_zero, zero_mul, Function.comp_def] using!
      ((he.const_mul (2 * r ^ (-(d : ℝ)) * (C : ℝ))).mul hk).mul_const (1 - r))
  have hl := (tendsto_spatialWeightedDirichletEnergy hus hμ hφ.continuous hφc a 1).sub
    (tendsto_spatialWeightedDirichletEnergy hus hμ hφ.continuous hφc (r • a) r)
  simpa only [Real.one_rpow, one_mul, inv_one, one_smul, sub_eq_zero] using
    tendsto_nhds_unique hl hz

/-- The local homogeneous identity holds for every compactly supported continuous
profile, including against any singular part of the limiting energy measure. -/
theorem energyMeasure_limit_radial_invariance
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {us : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hball : Metric.ball (0 : E) 2 ⊆ Ω)
    {μ : FiniteMeasure E} (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) l (𝓝 μ))
    (hrad : Tendsto (fun i => ∫ y in Ω, ‖weakDifferential (hus i) y y‖ ^ 2) l (𝓝 0))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a : E) (ha : ‖a‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ y, φ (y - a) ∂(μ : Measure E)) =
      r ^ (2 - (d : ℝ)) * ∫ y, φ (r⁻¹ • (y - r • a)) ∂(μ : Measure E) := by
  apply integral_comp_eq_mul_integral_comp_of_lipschitz_tests
    (by fun_prop) (by fun_prop) _ Metric.isOpen_ball _ hφ hφc hφs
  intro ψ C hψ hψc hψs
  exact energyMeasure_limit_radial_invariance_of_lipschitz
    hus hs hΩ hΩb hball hμ hrad hψ hψc hψs a ha hr hr1
end DeGiorgi
