/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.SourceRotations
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Isotropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.SixRotations
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.RotationalEnd

/-! # Rigidity of a steady four-orbifold with a spherical cylindrical tangent flow

The tangent-flow input, the linear input of Law, the normalized Bryant reference,
and the orbifold positive mass theorem are explicit parameters. The specialization in
`Bryant.Four.Uniqueness` supplies the constructed Bryant reference. The conclusion
identifies the original metric up to its Hamilton scale and the original potential
up to its minimum, on a single smooth isometry in every original orbifold chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [MetricSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The global drift identity for each invariant field transfers to the regular
exterior. Mixed transport and the fixed circle then recover each pure rotation. -/
theorem SphericalExterior.sixRotationStrainJets [SecondCountableTopology X] [ConnectedSpace X]
    (E : SphericalExterior g f) (hs : SolitonEquations g f)
    (hpr : IsProperMap (f : X → ℝ)) (hL : LawInput E.exterior E.chart) :
    SixRotationStrainJets E.chart.gram := by
  obtain ⟨L, hL₀, hvol⟩ := (E.bounds hs).volume_growth
  have hneg := E.exterior.integrable_exp_neg_half_onExterior hs hpr hL₀ hvol
  have hb := E.bounds hs
  have hg := E.chart.weakSphericalGeometry_of_gram hb.uniform_round hb.gram_jets hb.scalar_leading
  intro i j hij
  obtain ⟨D⟩ := hL.rotations i j hij
  obtain ⟨c, hc⟩ := D.exists_constant hs hpr (inner_planeGenerator_self _ _) hL.stability
  exact D.onExterior.coordinate_strain_jets i j hij hg (E.exterior.soliton hs) hneg c hc

/-- A steady singularity model with round spherical cylinder at infinity is Bryant
up to the determined scale for the specified reference, given spherical end geometry,
Law's estimates and orbifold positive mass rigidity. -/
theorem CylindricalModel.isBryantUpToScale (H : CylindricalModel g f) (m : BryantModel)
    (hG : SphericalEndInput g f) (hL : LawSourceInput hG) (hPM : PositiveMassTheorem X) :
    IsBryantUpToScale m g f := by
  let : ConnectedSpace X := H.connected
  let : CompleteSpace X := H.complete
  let : SecondCountableTopology X := H.limits.secondCountable
  obtain ⟨p, C, hC, hp, he, hs, hpr, hb⟩ := H.normalize_with_end hG
  let E := hG.normalized H p C hC hp he
  have hrot := E.sixRotationStrainJets hs hpr (hL H p C hC hp he)
  have hR := E.chart.scalar_zero_of_leading hb.scalar_leading
  have hweak := E.chart.weakSphericalGeometry_of_gram hb.uniform_round hb.gram_jets
    hb.scalar_leading
  exact ⟨p, C, hC, hp, he, E.identifies m hPM H.length hs hpr
    (E.chart.scalar_oscillation_of_sixRotationStrains hb.gram_jets hR hrot)
    (E.chart.tangentialRicciSmall_of_sixRotationStrains (E.exterior.soliton hs) hweak hR hrot)⟩

/-- In particular every point of the original atlas has trivial stabilizer. -/
theorem IsBryantUpToScale.regular {m : BryantModel} (h : IsBryantUpToScale m g f) (p : X) :
    A.Regular p := by
  obtain ⟨_, _, _, _, _, ⟨e⟩⟩ := h
  exact e.trivial p

end BryantOrbifold
