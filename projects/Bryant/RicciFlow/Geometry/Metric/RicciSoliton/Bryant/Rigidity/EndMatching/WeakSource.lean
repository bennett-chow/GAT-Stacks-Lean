/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawInputs
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceRound

/-! # Weak spherical-end inputs for the six corrected rotations -/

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

/-- The four quantitative bounds required by the field correction follow from normal
Gram jets, uniform angular roundness and the uniform scalar leading term. -/
theorem weakSphericalGeometry_of_gram (hr : C.UniformRoundLimit)
    (hg : PolynomialJetGrowth C.gram)
    (hl : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) ∞₄ (𝓝 (3 / 2 : ℝ))) :
    C.WeakSphericalGeometry := by
  have hR := C.scalar_zero_of_leading hl
  have hi := hr.inverse_ellipticity C hR
  exact ⟨hr.pointwise C, hg, C.polynomial_chartScalar hg hR,
    ⟨1, by simpa only [pow_one] using hi⟩, hi.mono (fun x hx z _ => hx z)⟩

end BryantBlueprint.NormalEndChart
