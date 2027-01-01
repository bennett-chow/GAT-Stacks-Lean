/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.GramReconstruction

/-! # Increasing the normal metric regularity by one derivative -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The current-order radial evolution and the next-order scalar estimate, together with the
fixed-height angular derivatives, control the next-order full Cartesian metric. -/
theorem gramJet_succ_of_evolution {n : ℕ} (ha : C.BoundedAngularMetricJets)
    (hR : JetBoundAlong id (n + 1) (fun x => metricScalarAt g (C.chart x)))
    (hl : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0))
    (ht : ∀ v w : Cart, JetBoundAlong radialParameter n (timePartial (C.polarGram v w))) :
    JetBoundAlong id (n + 1) C.gram := by
  apply C.gramJet_of_polar _ hR hl
  intro v w
  exact JetBoundAlong.of_angular_time (C.polarGram_eventually_smooth v w)
    (fun j _ => ha.angularSize C v w j) (ht v w)

end BryantBlueprint.NormalEndChart
