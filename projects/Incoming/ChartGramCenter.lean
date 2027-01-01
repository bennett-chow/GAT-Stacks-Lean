/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the chart and tangent volume coefficients.
-/
import KltFrameMetric

/-! # The volume coefficient at the center of a fixed holomorphic chart

Use the real basis induced by E for the chart Haar measure and for both
Gram determinants. Only the value at the center enters the scalar speed.
Spatial derivatives of the density must keep the chart fixed.
-/

noncomputable section

open Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

/-- The inverse chart has identity derivative at the center. Thus n! times
the chart volume density there equals the coefficient in the tangent basis. -/
theorem chart_gram_center (E : Module.Basis Iₙ ℂ F)
    (g : SmoothRiemannianMetric II V) (v : V) :
    ((Module.finrank ℂ F).factorial : ℝ) *
      MixedTrace.chartGramDensity g (chartAt F v) (complexRealBasis (E := F) E)
        (chartAt F v v) = kltCoefficient E g v := by
  let c := chartAt F v
  let b := complexRealBasis (E := F) E
  let L := fun z => (mfderiv II II c.symm z : F →L[ℝ] F)
  have hL : L (c v) = ContinuousLinearMap.id ℝ F := by
    have h := mfderivWithin_range_extChartAt_symm (I := II) (x := v)
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
    exact h
  let D := fun (x : V) (A : F →L[ℝ] F) =>
    Real.sqrt (Matrix.det (fun i j : Fin (Module.finrank ℂ F * 2) =>
      g.inner x (A (b i)) (A (b j))))
  change ((Module.finrank ℂ F).factorial : ℝ) * D (c.symm (c v)) (L (c v)) =
    ((Module.finrank ℂ F).factorial : ℝ) * D v (ContinuousLinearMap.id ℝ F)
  rw [hL, c.left_inv (mem_chart_source F v)]

/-- Use the same chart and Haar normalization for the metric and adapted
volume at v. The denominator is the central value of the fixed chart law. -/
theorem chart_center_speed (E : Module.Basis Iₙ ℂ F)
    (g : SmoothRiemannianMetric II V) (D : V → F → ℝ) (v : V)
    {φ : ℝ → ℝ} {t : ℝ}
    (hv : HasDerivAt φ (2 * Real.log ((((Module.finrank ℂ F).factorial : ℝ) *
      MixedTrace.chartGramDensity g (chartAt F v) (complexRealBasis (E := F) E)
        (chartAt F v v)) / D v (chartAt F v v))) t) :
    HasDerivAt φ (2 * Real.log (kltCoefficient E g v / D v (chartAt F v v))) t := by
  rwa [chart_gram_center E g v] at hv

end MMPCheck
end
