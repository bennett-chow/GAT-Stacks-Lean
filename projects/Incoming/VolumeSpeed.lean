/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the prescribed adapted volume.
-/
import VolumeDensity

/-! # Scalar speed relative to a fixed volume

The two coordinate densities must use the same Haar normalization.
The reference metric cancels out at the chart center.
-/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)


variable [FiniteDimensional ℂ F] [T2Space V] [SigmaCompactSpace V]

/-- The scalar equation in the volume R times n! times the reference
volume gives the required chart equation on the actual flow metric. -/
theorem volume_speed (E : Module.Basis Iₙ ℂ F) (h g : SmoothRiemannianMetric II V)
    (R : V → ℝ) (v : V) (hR : 0 < R v) {φ : ℝ → ℝ} {t : ℝ}
    (hs : HasDerivAt φ (2 * Real.log (riemannianVolumeDensity h g v / R v)) t) :
    HasDerivAt φ (2 * Real.log ((((Module.finrank ℂ F).factorial : ℝ) *
      MixedTrace.chartGramDensity g (chartAt F v) (complexRealBasis (E := F) E)
        (chartAt F v v)) / adaptedDensity E h R v (chartAt F v v))) t := by
  rw [chart_gram_center E g v, adapted_density_center]
  have hp := (MixedTrace.metricGram_posDef h v (complexRealBasis (E := F) E)).det_pos
  have gp := (MixedTrace.metricGram_posDef g v (complexRealBasis (E := F) E)).det_pos
  have hvd := MixedTrace.riemannianVolumeDensity_eq_gram_ratio h g v (complexRealBasis (E := F) E)
  rw [Real.sqrt_div gp.le] at hvd
  have eq : kltCoefficient E g v / (R v * kltCoefficient E h v) =
      riemannianVolumeDensity h g v / R v := by
    rw [hvd]
    unfold kltCoefficient
    have hh := (Real.sqrt_pos.mpr hp).ne'
    have hf : ((Module.finrank ℂ F).factorial : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    field_simp
  rwa [eq]

end MMPCheck
end
