/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Rotations.OrbifoldStrain
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Rotations.Smooth
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.OrbifoldStableTensor

/-! # The weighted Law rotation on an isolated orbifold

A single global harmonic vector supplies its genuine global strain. Law's
decay modulo Ricci gives one coefficient on the smooth exterior. The same
coefficient corrects the global orbifold tensor in the weighted integral.
-/

noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint BryantLaw
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
local notation "L∞" => comap (norm : V → ℝ) atTop

/-- A global harmonic orbifold rotation with an exterior deformation estimate
satisfies every field, realization, and integrability clause of Law's input. -/
theorem SphericalExterior.lawRotation_with_strain_bound (E : SphericalExterior g f)
    (hs : SolitonEquations g f) (hp : IsProperMap (f : X → ℝ)) (K : V →L[ℝ] V)
    (W : VectorField A) (Y : E.exterior.VectorRepresentative W)
    (hW : ∀ p z, weightedVectorLaplacian (g.lift p) (-(f.lift p)) (W.lift p) z = 0)
    (hY : ∀ y, weightedVectorLaplacian E.exterior.metric (-E.exterior.potential) Y.field y = 0)
    (hclose : ∃ B : ℝ, ∀ᶠ x in L∞, E.chart.gram x (E.chart.chartField Y.field x - K x)
      (E.chart.chartField Y.field x - K x) ≤ B ^ 2)
    {L t : ℝ} (hL : 0 ≤ L) (hdec : ∀ y, t ≤ E.exterior.potential y →
      tensorSquare E.exterior.metric (vectorStrainField E.exterior.metric Y.field) y ≤
        L / E.exterior.potential y) :
    ∃ data : LawRotation E.exterior E.chart K, ∀ y, t ≤ E.exterior.potential y →
      normSq0S E.exterior.metric y 2 (data.endStrain.field y) ≤ L / E.exterior.potential y := by
  let H := Y.strain.field
  have hE := E.exterior.soliton hs
  have hH := lawStrainStability_of_steady hE.soliton Y.field H hY Y.strain_realizes
  have hsym (y : E.Space) (a b : TangentSpace model y) :
      H y (vec2 (I := model) a b) = H y (vec2 (I := model) b a) := by
    rw [Y.strain_realizes, Y.strain_realizes, lieDerivMetric_eq_symm_metricNabla,
      lieDerivMetric_eq_symm_metricNabla]
    exact add_comm ..
  obtain ⟨hhalf, hb⟩ := E.chart.half_power_of_square H hL hdec
  obtain ⟨c,hc,_⟩ := E.stable_tensor_weighted_modulo_ricci hs hp (W.strain g) Y.strain
    hH hsym (Real.sqrt_nonneg L) hhalf
  exact ⟨⟨W, W.strain g, Y, Y.strain, W.strain_realizes g, Y.strain_realizes, hW, hY,
    hclose, ⟨L, hb⟩, c, hc⟩, hdec⟩

/-- The global harmonic extension yields a witness of the orbifold rotation contract. -/
theorem SphericalExterior.lawRotation_of_harmonic (E : SphericalExterior g f)
    (hs : SolitonEquations g f) (hp : IsProperMap (f : X → ℝ)) (K : V →L[ℝ] V)
    (W : VectorField A) (Y : E.exterior.VectorRepresentative W)
    (hW : ∀ p z, weightedVectorLaplacian (g.lift p) (-(f.lift p)) (W.lift p) z = 0)
    (hY : ∀ y, weightedVectorLaplacian E.exterior.metric (-E.exterior.potential) Y.field y = 0)
    (hclose : ∃ B : ℝ, ∀ᶠ x in L∞, E.chart.gram x (E.chart.chartField Y.field x - K x)
      (E.chart.chartField Y.field x - K x) ≤ B ^ 2)
    {L t : ℝ} (hL : 0 ≤ L) (hdec : ∀ y, t ≤ E.exterior.potential y →
      tensorSquare E.exterior.metric (vectorStrainField E.exterior.metric Y.field) y ≤
        L / E.exterior.potential y) : Nonempty (LawRotation E.exterior E.chart K) := by
  obtain ⟨data,_⟩ := E.lawRotation_with_strain_bound hs hp K W Y hW hY hclose hL hdec
  exact ⟨data⟩

end BryantOrbifold
