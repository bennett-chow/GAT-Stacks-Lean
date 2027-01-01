/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.SpatialWeightedEnergy
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.ContinuousMap.CompactlySupported


/-!
# Finite energy measures of weak Sobolev maps

The measure is the actual Dirichlet density times restricted volume. Its weak
limits may contain defect energy; no limit map or strong convergence is assumed.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents` and
`c:radial_weighted_estimate`, snapshot `received-2026-10-23`.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The finite Dirichlet energy measure, with no factor `1/2`. -/
def weakEnergyMeasure (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) :
    FiniteMeasure E :=
  ⟨(volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (weakEnergyDensity hu x)),
    isFiniteMeasure_withDensity_ofReal (integrable_weakEnergyDensity hu).2⟩

/-- Testing the energy measure is exactly integration against the weak energy density. -/
theorem integral_weakEnergyMeasure
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (φ : E → ℝ) :
    (∫ x, φ x ∂(weakEnergyMeasure hu : Measure E)) =
      ∫ x in Ω, weakEnergyDensity hu x * φ x := by
  rw [weakEnergyMeasure, FiniteMeasure.toMeasure_mk,
    integral_withDensity_eq_integral_toReal_smul₀
      (integrable_weakEnergyDensity hu).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weakEnergyDensity_nonneg hu _), smul_eq_mul]

/-- Total energy is the total mass of the actual finite energy measure. -/
theorem weakEnergyMeasure_real_univ
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) :
    (weakEnergyMeasure hu : Measure E).real univ = ∫ x in Ω, weakEnergyDensity hu x := by
  simpa only [integral_const, smul_eq_mul, mul_one] using
    integral_weakEnergyMeasure hu (fun _ => 1)

/-- The energy measure is concentrated on every measurable set containing its domain. -/
theorem weakEnergyMeasure_compl_eq_zero
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {S : Set E} (hS : MeasurableSet S) (hΩS : Ω ⊆ S) : weakEnergyMeasure hu Sᶜ = 0 := by
  apply (FiniteMeasure.null_iff_toMeasure_null (weakEnergyMeasure hu) Sᶜ).mpr
  apply withDensity_absolutelyContinuous (volume.restrict Ω)
    (fun x => ENNReal.ofReal (weakEnergyDensity hu x))
  rw [Measure.restrict_apply hS.compl]
  have he : Sᶜ ∩ Ω = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1 (hΩS hx.2)
  rw [he, measure_empty]

/-- Changing representatives or weak-gradient witnesses does not change the measure. -/
theorem weakEnergyMeasure_eq_of_ae_eq (hΩ : IsOpen Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) : weakEnergyMeasure hu = weakEnergyMeasure hv := by
  apply Subtype.ext
  apply withDensity_congr_ae
  filter_upwards [weakEnergyDensity_ae_eq hΩ hu hv huv] with x hx
  rw [hx]

/-- The usual bounded-continuous tests of weak measure convergence are precisely
weighted energy convergence. -/
theorem tendsto_integral_weakEnergyDensity_mul
    {ι : Type*} {l : Filter ι} {us : ι → E → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    {μ : FiniteMeasure E} (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) l (𝓝 μ))
    (φ : E →ᵇ ℝ) :
    Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * φ x) l
      (𝓝 (∫ x, φ x ∂(μ : Measure E))) := by
  simpa only [integral_weakEnergyMeasure] using
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ φ

/-- Weak convergence of finite energy measures also controls their total energy. -/
theorem tendsto_integral_weakEnergyDensity
    {ι : Type*} {l : Filter ι} {us : ι → E → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    {μ : FiniteMeasure E} (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) l (𝓝 μ)) :
    Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x) l
      (𝓝 ((μ : Measure E).real univ)) := by
  simpa only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one,
    integral_const, smul_eq_mul] using tendsto_integral_weakEnergyDensity_mul hus hμ 1

/-- Compact continuous spatial profiles pass to the actual weak energy-measure limit. -/
theorem tendsto_spatialWeightedDirichletEnergy
    {ι : Type*} {l : Filter ι} {us : ι → E → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    {μ : FiniteMeasure E} (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) l (𝓝 μ))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (a : E) (r : ℝ) :
    Tendsto (fun i => spatialWeightedDirichletEnergy (hus i) φ a r) l
      (𝓝 (r ^ (2 - (d : ℝ)) * ∫ x, φ (r⁻¹ • (x - a)) ∂(μ : Measure E))) := by
  let f : CompactlySupportedContinuousMap E ℝ := ⟨⟨φ, hφ⟩, hφc⟩
  let g : E →ᵇ ℝ := f.toBoundedContinuousFunction.compContinuous
    ⟨fun x => r⁻¹ • (x - a), by fun_prop⟩
  exact (tendsto_integral_weakEnergyDensity_mul hus hμ g).const_mul _
end DeGiorgi

open MeasureTheory Filter Set
open scoped Topology

namespace DeGiorgi

/-- A single nonnegative cutoff energy test supplies an actual local energy bound,
even when the domains and finite target dimensions vary along the filter. -/
theorem eventually_integral_weakEnergyDensity_ball_le_of_cutoff_test
    {d : ℕ} {ι : Type*} {l : Filter ι}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin d))} {targetDim : ι → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) (Ω i))
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hχnonneg : ∀ y, 0 ≤ χ y)
    {x : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hχone : EqOn χ (fun _ => 1) (Metric.ball x R))
    (hballs : ∀ᶠ i in l, Metric.ball x R ⊆ Ω i)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (htest : Tendsto (fun i => ∫ y in Ω i, weakEnergyDensity (hus i) y * χ y)
      l (𝓝 (∫ y, χ y ∂μ))) :
    ∀ᶠ i in l, (∫ y in Metric.ball x R, weakEnergyDensity (hus i) y) ≤
      (∫ y, χ y ∂μ) + 1 := by
  obtain ⟨C, hC⟩ := hχc.exists_bound_of_continuous hχ
  have hupper := htest.eventually (eventually_le_nhds (lt_add_one _))
  filter_upwards [hballs, hupper] with i hball hi
  have hprod : IntegrableOn (fun y => weakEnergyDensity (hus i) y * χ y) (Ω i) :=
    (integrable_weakEnergyDensity (hus i)).mul_bdd (c := C)
      hχ.aestronglyMeasurable (Eventually.of_forall hC)
  calc
    (∫ y in Metric.ball x R, weakEnergyDensity (hus i) y) =
        ∫ y in Metric.ball x R, weakEnergyDensity (hus i) y * χ y := by
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      simp only [hχone hy, mul_one]
    _ ≤ ∫ y in Ω i, weakEnergyDensity (hus i) y * χ y :=
      setIntegral_mono_set hprod
        (Eventually.of_forall fun y =>
          mul_nonneg (weakEnergyDensity_nonneg (hus i) y) (hχnonneg y))
        (Eventually.of_forall fun y hy => hball hy)
    _ ≤ (∫ y, χ y ∂μ) + 1 := hi

end DeGiorgi
