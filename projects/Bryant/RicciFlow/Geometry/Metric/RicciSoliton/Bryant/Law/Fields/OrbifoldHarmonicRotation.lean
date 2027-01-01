/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ExteriorField
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ExteriorCorrectionEstimates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Rotations.OrbifoldRegularField
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.OrbifoldReduction

/-! # Harmonic orbifold rotations from quantitative estimates on the uncorrected rotation

The smooth drift solution is obtained on the regular manifold by weighted
Dirichlet exhaustion, extended across each isolated chart center by capacity
and transposition, and identified on overlaps and with the named exterior.
The derivative estimate on that exterior supplies half-power strain decay.
-/

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Integral.DivergenceTheorem BryantBlueprint BryantLaw
open scoped Manifold ContDiff Topology
namespace BryantOrbifold.SphericalExterior
variable {X : Type*} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A} (E : SphericalExterior g f)
local notation "NV" => Cₛ^∞⟮model; V, (TangentSpace model : E.Space → Type _)⟯
local notation "L∞" => comap (norm : V → ℝ) atTop

/-- The harmonic replacement on the original orbifold realizes the prescribed
rotation to bounded error and its Lie strain is of order `f^{-1/2}` at infinity. -/
theorem exists_harmonic_rotation_of_forcing (hs : SolitonEquations g f)
    (hp : IsProperMap (f : X → ℝ)) (K : V →L[ℝ] V) (U : NV)
    (hU : ∀ᶠ x in L∞, E.chart.chartField U x = K x)
    {t e B D J : ℝ} (he : 0 < e) (hB : 0 ≤ B) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hq : ∀ y, t ≤ E.exterior.potential y →
      let q := weightedVectorLaplacian E.exterior.metric (-E.exterior.potential) U y
      √(E.exterior.metric.inner y q q) ≤ B * (E.exterior.potential y) ^ (-e - 1))
    (hd : ∀ y, t ≤ E.exterior.potential y →
      let Q := weightedVectorLaplacianSection E.exterior.metric (-E.exterior.potential) U
      √(tensorSquare E.exterior.metric (metricNabla0S E.exterior.metric
        (metricDualOneForm E.exterior.metric Q)) y) ≤
        D / (E.exterior.potential y * √(E.exterior.potential y)))
    (hj : ∀ y, t ≤ E.exterior.potential y →
      tensorSquare E.exterior.metric (vectorStrainField E.exterior.metric U) y ≤
        J / E.exterior.potential y) :
    ∃ (Z : VectorField A) (Y : E.exterior.VectorRepresentative Z),
      (∀ p z, weightedVectorLaplacian (g.lift p) (-(f.lift p)) (Z.lift p) z = 0) ∧
      (∀ y, weightedVectorLaplacian E.exterior.metric (-E.exterior.potential) Y.field y = 0) ∧
      (∃ b : ℝ, ∀ᶠ x in L∞, E.chart.gram x (E.chart.chartField Y.field x - K x)
        (E.chart.chartField Y.field x - K x) ≤ b ^ 2) ∧
      ∃ L t' : ℝ, 0 ≤ L ∧ ∀ y, t' ≤ E.exterior.potential y →
        tensorSquare E.exterior.metric (vectorStrainField E.exterior.metric Y.field) y ≤
          L / E.exterior.potential y := by
  let _ : Nonempty A.regularOpen := ⟨E.exterior.toRegular (E.chart.chart 0)⟩
  obtain ⟨W, Ug, S, b, hb, hW, hsing, hpull, hUg, hS, hbound⟩ :=
    E.exterior.exists_regular_harmonic_of_forcing hs hp U he hq
  obtain ⟨Z, hZ, hReg⟩ := hs.exists_harmonic_orbifold_field W hW
    (fun p h => ⟨b, hsing p h⟩)
  let Y := E.exterior.representativeOfRegular W Z hReg
  have hY := E.exterior.pull_regular_harmonic W hW
  obtain ⟨hclose, hstrain⟩ := E.chart.exterior_rotation_estimates (E.exterior.soliton hs)
    E.estimates.curvature K U Ug S Y.field hU hb.le hbound hUg hpull hS he hB hD hJ hq hd hj
  exact ⟨Z, Y, hZ, hY, ⟨b, hclose⟩, hstrain⟩

end BryantOrbifold.SphericalExterior
