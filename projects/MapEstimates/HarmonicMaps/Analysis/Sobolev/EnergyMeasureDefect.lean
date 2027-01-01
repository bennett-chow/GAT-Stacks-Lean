/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyMeasure
import HarmonicMaps.MeasureTheory.WeakL2Energy
import HarmonicMaps.MeasureTheory.ContinuousTestOrder
import DifferentialGeometry.External.DeGiorgi.WeakFormulation.SmoothTests
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Weak lower semicontinuity and defect energy

If actual coordinate weak gradients converge weakly in L² and their energy
measures converge weakly, the limiting measure dominates the limit map's energy.
The difference is a genuine nonnegative finite measure. Neither stationarity of
the sequence nor stationarity of the limit is required for this conclusion.

Source: Chow--Jiang--Naber, `Chapter4.tex`, proof of `t:stationary_tangents`(1),
snapshot `received-2026-10-23`. This supplies the omitted lower-semicontinuity
justification, conditional on the actual weak Sobolev convergence. Extraction of
the map and exhaustion of expanding blow-up domains remain separate obligations.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {us : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
  {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Weighted weak lower semicontinuity for the actual Sobolev Dirichlet density. -/
theorem integral_weight_mul_weakEnergyDensity_le_liminf
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (hweak : ∀ a (F : Lp E 2 (volume.restrict Ω) →L[ℝ] ℝ),
      Tendsto (fun i => F (gradLpOfWitness (hus i a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a)))))
    {φ : E → ℝ} (hφ : AEStronglyMeasurable φ (volume.restrict Ω))
    (hφ₀ : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ φ x)
    {C : ℝ} (hC : ∀ᵐ x ∂volume.restrict Ω, ‖φ x‖ ≤ C) :
    (∫ x in Ω, φ x * weakEnergyDensity hv x) ≤
      liminf (fun i => ∫ x in Ω, φ x * weakEnergyDensity (hus i) x) atTop := by
  have heq {w : E → EuclideanSpace ℝ (Fin n)}
      (hw : ∀ a, MemW1pWitness 2 (fun x => w x a) Ω) :
      (∫ x in Ω, φ x * ∑ a, ‖gradLpOfWitness (hw a) x‖ ^ 2) =
        ∫ x in Ω, φ x * weakEnergyDensity hw x := by
    apply integral_congr_ae
    have hae (a : Fin n) : (fun x => gradLpOfWitness (hw a) x) =ᵐ[volume.restrict Ω]
        (hw a).weakGrad := (hw a).weakGrad_memLp.coeFn_toLp
    filter_upwards [ae_all_iff.mpr hae] with x hx
    rw [weakEnergyDensity_eq_sum_norm_weakGrad]
    congr 1
    exact Finset.sum_congr rfl fun a _ => congrArg (fun z : E => ‖z‖ ^ 2) (hx a)
  simpa only [heq] using integral_weight_mul_sum_norm_sq_le_liminf_of_weak
    (fun i a => gradLpOfWitness (hus i a)) (fun a => gradLpOfWitness (hv a))
    hweak hφ hφ₀ hC

/-- A weak limit of energy measures dominates the energy of the weak Sobolev limit. -/
theorem weakEnergyMeasure_le_of_tendsto
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (hweak : ∀ a (F : Lp E 2 (volume.restrict Ω) →L[ℝ] ℝ),
      Tendsto (fun i => F (gradLpOfWitness (hus i a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a)))))
    {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ)) :
    (weakEnergyMeasure hv : Measure E) ≤ (μ : Measure E) := by
  apply Measure.le_of_integral_boundedContinuousFunction_le
  intro φ hφ₀
  have hlsc := integral_weight_mul_weakEnergyDensity_le_liminf hus hv hweak
    φ.continuous.aestronglyMeasurable (Eventually.of_forall hφ₀)
    (Eventually.of_forall φ.norm_coe_le_norm)
  have hlim := tendsto_integral_weakEnergyDensity_mul hus hμ φ
  rw [integral_weakEnergyMeasure]
  simpa only [mul_comm, hlim.liminf_eq] using hlsc

/-- The missing energy is a nonnegative finite measure, without any stationarity
assumption on the weak limit. -/
theorem exists_energy_defect_measure
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (hweak : ∀ a (F : Lp E 2 (volume.restrict Ω) →L[ℝ] ℝ),
      Tendsto (fun i => F (gradLpOfWitness (hus i a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a)))))
    {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ)) :
    ∃ ν : FiniteMeasure E, μ = weakEnergyMeasure hv + ν := by
  let ν : FiniteMeasure E := ⟨(μ : Measure E) - (weakEnergyMeasure hv : Measure E),
    inferInstance⟩
  refine ⟨ν, ?_⟩
  apply Subtype.ext
  change (μ : Measure E) = (weakEnergyMeasure hv : Measure E) +
    ((μ : Measure E) - (weakEnergyMeasure hv : Measure E))
  rw [add_comm, Measure.sub_add_cancel_of_le (weakEnergyMeasure_le_of_tendsto hus hv hweak hμ)]
end DeGiorgi
