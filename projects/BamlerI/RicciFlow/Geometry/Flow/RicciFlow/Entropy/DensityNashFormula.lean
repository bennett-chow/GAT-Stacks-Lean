/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityFunctionals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The continuous-integrand formula for density Nash entropy

The actual Riemannian-volume mass is retained in the general identity.
Continuous densities may be signed or vanish: the zero case is handled
before using the logarithmic quotient identity. The probability formula
is a specialization, without changing the reference volume.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Density Nash entropy equals its continuous `negMulLog` integral minus
the normalization multiplied by the actual mass. No sign or unit-mass
assumption is imposed on the continuous density. -/
theorem densityNashEntropy_eq_integral_negMulLog
    (g : SmoothRiemannianMetric I M) {τ : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : Continuous u) :
    densityNashEntropy g τ u =
      (∫ y, Real.negMulLog (u y) ∂riemannianVolumeMeasure (I := I) (M := M) g) -
        (∫ y, u y ∂riemannianVolumeMeasure (I := I) (M := M) g) *
          ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)) -
        (Module.finrank ℝ E : ℝ) / 2 := by
  let : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hi := hu.integrable_of_hasCompactSupport (μ :=
    riemannianVolumeMeasure (I := I) (M := M) g) (HasCompactSupport.of_compactSpace _)
  have he : Integrable (fun y => Real.negMulLog (u y))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (Real.continuous_negMulLog.comp hu).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp (y : M) :
      u y * perelmanPotential (Module.finrank ℝ E) τ u y =
        Real.negMulLog (u y) -
          u y * ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)) := by
    by_cases hy : u y = 0
    · simp [hy, Real.negMulLog_def]
    · unfold perelmanPotential
      rw [Real.log_div hy (prefactor_pos (Module.finrank ℝ E) hτ).ne',
        log_prefactor (Module.finrank ℝ E) hτ, Real.negMulLog_def]
      ring
  unfold densityNashEntropy
  simp_rw [hp]
  rw [integral_sub (f := fun y => Real.negMulLog (u y))
    (g := fun y => u y * ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)))
    he (hi.mul_const _), integral_mul_const]

/-- The mass-one density Nash formula over the unchanged actual volume.
Zero values are allowed, and nonnegativity is not needed for the identity. -/
theorem densityNashEntropy_eq_integral_negMulLog_of_integral_eq_one
    (g : SmoothRiemannianMetric I M) {τ : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : Continuous u)
    (hmass : (∫ y, u y ∂riemannianVolumeMeasure (I := I) (M := M) g) = 1) :
    densityNashEntropy g τ u =
      (∫ y, Real.negMulLog (u y) ∂riemannianVolumeMeasure (I := I) (M := M) g) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ) -
        (Module.finrank ℝ E : ℝ) / 2 := by
  rw [densityNashEntropy_eq_integral_negMulLog g hτ hu, hmass, one_mul]

end DifferentialGeometry.PDE.RicciFlow.Entropy
