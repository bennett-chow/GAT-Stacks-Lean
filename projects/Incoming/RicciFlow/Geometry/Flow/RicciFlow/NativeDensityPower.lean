/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBandWidth

/-! # A positive power gain from the proper density -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

open UniformSpace

/-- A single coefficient works for every measurable event. -/
def nativeDensityPowerContract : Prop :=
  ∀ {R : Type*} [MeasurableSpace R] (η : Measure R) [IsFiniteMeasure η]
    (p q : ℝ) (H : R → ℝ), p.HolderConjugate q →
    (∀ x, 0 ≤ H x) → MemLp H (ENNReal.ofReal p) η →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Set R, MeasurableSet B →
      (η.withDensity (fun x => ENNReal.ofReal (H x))).real B ≤ C * η.real B ^ (1 / q)

/-- Use the indicator of each event with the same proper density. -/
theorem native_density_power : nativeDensityPowerContract := by
  intro R _ η _ p q H hpq hH hi
  have hi₁ : Integrable H η := hi.integrable (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hpq.lt.le)
  let C := (∫ x, H x ^ p ∂η) ^ (1 / p)
  have hc : 0 ≤ C := Real.rpow_nonneg
    (integral_nonneg fun x => Real.rpow_nonneg (hH x) _) _
  refine ⟨C, hc, ?_⟩
  intro B hB
  let g := B.indicator (1 : R → ℝ)
  have hg (x : R) : 0 ≤ g x := by
    by_cases hx : x ∈ B <;> simp [g, hx]
  have hm : MemLp g (ENNReal.ofReal q) η :=
    (memLp_indicator_iff_restrict hB).mpr (memLp_const (1 : ℝ))
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ hH) (ae_of_all _ hg) hi hm
  have hq := hpq.right_pos.ne'
  have hpow : (fun x => g x ^ q) = g := by
    funext x
    by_cases hx : x ∈ B <;> simp [g, hx, Real.zero_rpow hq]
  have hmul : (fun x => H x * g x) = B.indicator H := by
    funext x
    by_cases hx : x ∈ B <;> simp [g, hx]
  rw [hpow, hmul, integral_indicator hB, show (∫ x, g x ∂η) = η.real B from
    integral_indicator_one hB] at hh
  rw [measureReal_def, withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal hi₁.integrableOn (ae_of_all _ hH),
    ENNReal.toReal_ofReal (integral_nonneg hH)]
  exact hh

end DifferentialGeometry.PDE.RicciFlow
end
