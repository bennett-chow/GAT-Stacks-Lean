/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.MatchedEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ShearDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ScalarRotation

/-! # Matching the end from the six rotation strains

The exterior source supplies the normal-flow chart, the round leading term, weak metric
jets, and the leading scalar asymptotic. The linear rotation argument supplies the
six genuine strains. These data determine the scalar phase and the full matched end
of the positive normalized four-dimensional Bryant model.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Complete nonlinear end matching from the actual six corrected rotation estimates and
the standard weak spherical asymptotics. Both scalar oscillation and tangential Ricci
isotropy are derived in the same normal-flow chart. -/
theorem exists_bryant_matchedEnd_of_sixRotationStrains
    (m : BryantModel) (hsol : PositiveSolitonChart g f)
    (hr : C.UniformRoundLimit) (hg : PolynomialJetGrowth C.gram)
    (hl : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) ∞₄ (𝓝 (3 / 2 : ℝ)))
    (hs : SixRotationStrainJets C.gram) :
    ∃ c : ℝ, HasMatchedEnd g f m.polar.scalar m.polar.radius c := by
  have hR := C.scalar_zero_of_leading hl
  have hweak := C.weakSphericalGeometry_of_gram hr hg hl
  exact C.exists_bryant_matchedEnd m hsol hr hg hl
    (C.scalar_oscillation_of_sixRotationStrains hg hR hs)
    (C.tangentialRicciSmall_of_sixRotationStrains hsol hweak hR hs)

end BryantBlueprint.NormalEndChart
