/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RotationForcingBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Rotations.Normalization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Rotations.OrbifoldRotation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.OrbifoldHarmonicRotation

/-! # Law's steady linear estimates for the four-dimensional spherical end

The chart and its intrinsic geometric estimates are supplied by the spherical-end
input. The six harmonic rotations and their weighted corrections are constructed
on this same chart, also when the compact core has isolated orbifold points.
See Law, §3.1, Brendle, Lemma 4.1, and Zhao–Zhu, §§3–4.
-/

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint BryantLaw

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Every infinitesimal round rotation has a global harmonic extension with bounded
field error, half-power Lie strain, and an integrable correction by a single Ricci mode. -/
theorem NormalEndChart.exists_law_rotation (C : NormalEndChart g f)
    (hs : NormalizedSmoothSoliton g f) (he : IntrinsicSphericalEndEstimates C)
    (K : Cart →L[ℝ] Cart) (hK : ∀ v w, ⟪K v, w⟫_ℝ + ⟪v, K w⟫_ℝ = 0) :
    ∃ data : LawRotationData C K, ∃ L ≥ 0, ∃ t : ℝ,
      ∀ y, t ≤ f y → normSq0S g y 2 (data.strain y) ≤ L / f y := by
  obtain ⟨U,_,hU⟩ := C.exists_smooth_rotation_lift K
  obtain ⟨t,e,B,D,J,he',hB,hD,hJ,hq,hd,hj⟩ := C.rotation_forcing_bounds hs.toChart he K hK U hU
  exact C.lawRotationData_of_geometric_forcing hs he K U
    ((tendsto_comap.eventually_ge_atTop (C.start + 2)).mono hU) he' hB hD hJ hq hd hj

/-- The spherical-end geometry discharges the complete linear input to smooth Bryant rigidity. -/
theorem smoothLawInput_of_sphericalEnd (G : SmoothSphericalEndInput g f) : SmoothLawInput G := by
  apply smoothLawInput_of_rotations G
  intro H p C hC hp he i j _
  let E := G.normalized H p C hC hp he
  obtain ⟨data,_⟩ := E.val.exists_law_rotation (H.normalized_at G p C hC hp he) E.property
    (planeGenerator (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (planeGenerator_skew _ _)
  exact ⟨data⟩

end BryantBlueprint

namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- Each end rotation on the normalized orbifold extends through its uniformizers
and has a globally square-integrable Ricci correction in the orbifold volume measure. -/
theorem SphericalExterior.exists_law_rotation [SecondCountableTopology X]
    (E : SphericalExterior g f) (hs : SolitonEquations g f) (hp : IsProperMap (f : X → ℝ))
    (K : V →L[ℝ] V) (hK : ∀ v w, ⟪K v, w⟫_ℝ + ⟪v, K w⟫_ℝ = 0) :
    ∃ data : LawRotation E.exterior E.chart K, ∃ L ≥ 0, ∃ t : ℝ,
      ∀ y, t ≤ E.exterior.potential y →
        normSq0S E.exterior.metric y 2 (data.endStrain.field y) ≤ L / E.exterior.potential y := by
  obtain ⟨U,_,hU⟩ := E.chart.exists_smooth_rotation_lift K
  obtain ⟨t,e,B,D,J,he,hB,hD,hJ,hq,hd,hj⟩ := E.chart.rotation_forcing_bounds
    (E.exterior.soliton hs) E.estimates K hK U hU
  obtain ⟨W,Y,hW,hY,hclose,L,t',hL,hdec⟩ := E.exists_harmonic_rotation_of_forcing hs hp K U
    ((tendsto_comap.eventually_ge_atTop (E.chart.start + 2)).mono hU) he hB hD hJ hq hd hj
  obtain ⟨data,hdata⟩ := E.lawRotation_with_strain_bound hs hp K W Y hW hY hclose hL hdec
  exact ⟨data,L,hL,t',hdata⟩

/-- The geometric spherical-end input discharges the complete orbifold linear input. -/
theorem lawSourceInput_of_sphericalEnd (G : SphericalEndInput g f) : LawSourceInput G := by
  apply lawSourceInput_of_rotations G
  intro H
  let _ := H.limits.secondCountable
  intro p C hC hp he E i j _
  obtain ⟨hs,hproper⟩ := H.normalized_at G p C hC hp he
  obtain ⟨data,_⟩ := E.exists_law_rotation hs hproper
    (planeGenerator (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (planeGenerator_skew _ _)
  exact ⟨data⟩

end BryantOrbifold
