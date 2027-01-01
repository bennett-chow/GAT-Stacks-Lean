/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.SixRotations
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.RotationalEnd

/-! # Smooth Bryant uniqueness on the original singularity model

The theorem allows any specified Bryant reference. Its specialization in
`Bryant.Four.Uniqueness` uses the constructed model and takes three external inputs.
The six rotations, phase, sign, mass and recovery of the original soliton all use the
same Hamilton normalization and spherical end.
-/

open Set Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

theorem SmoothCylindricalModel.bryant (H : SmoothCylindricalModel g f) (m : BryantModel)
    (hend : SmoothSphericalEndInput g f) (hLaw : SmoothLawInput hend)
    (hmass : SmoothPositiveMassRigidity M) : IsBryantUpToScale m g f := by
  obtain ⟨p, C, hC, hp, he, hs, hb⟩ := H.normalize_with_end hend
  let E := (hend.normalized H p C hC hp he).val
  obtain ⟨hstable, hrot⟩ := hLaw H p C hC hp he
  obtain ⟨K, hK, hvol⟩ := hb.volume_growth
  have hw := E.weakSphericalGeometry_of_gram hb.uniform_round hb.gram_jets hb.scalar_leading
  have hj := sixRotationStrainJets_of_law E hw hs hstable hrot hK 3 hvol
  obtain ⟨a, hmatch⟩ := E.exists_bryant_matchedEnd_of_sixRotationStrains m hs.toChart
    hb.uniform_round hb.gram_jets hb.scalar_leading hj
  obtain ⟨T, hmetric, hpotential⟩ := m.smoothCriterion hmass _ _ hs a hmatch
  exact ⟨p, C, hC, T, hp, he, hmetric, hpotential⟩

end BryantBlueprint
