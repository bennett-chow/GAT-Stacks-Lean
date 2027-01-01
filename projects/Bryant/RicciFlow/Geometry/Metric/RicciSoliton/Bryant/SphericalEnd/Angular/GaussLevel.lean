/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.LevelMetric
import DifferentialGeometry.Geometry.Submanifold.Gauss
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence

/-! # Gauss curvature of the physical high levels

We apply Qin's Gauss equation to the immersion of the entire marked sphere.
Its induced metric is the angular metric before division by `4s`. The lower
four-tensor therefore acquires just one factor of `(4s)⁻¹`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Metric BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The unscaled induced metric of the level immersion at a regular high level. -/
def inducedLevelMetric (s : Ioi C.start) : SmoothRiemannianMetric (𝓡 3) S :=
  scaleMetric (4 * (s : ℝ)) (mul_pos (by norm_num) (C.start_pos.trans s.prop))
    (C.normalizedLevelMetric s)

/-- The level immersion pulls the soliton metric back to its unscaled induced metric. -/
theorem inducedLevelMetric_inner (s : Ioi C.start) (q : S) (X Y : TangentSpace (𝓡 3) q) :
    (C.inducedLevelMetric s).inner q X Y = g.inner (C.levelSphereMap s q)
      (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q X) (mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q Y) := by
  rw [inducedLevelMetric, scaleMetric_inner, C.normalizedLevelMetric_pullback_inner s.prop]
  field_simp [(C.start_pos.trans s.prop).ne']

/-- Ambient vector-valued second fundamental form of the actual soliton level. -/
def levelSecondFundamental (s : Ioi C.start) (q : S) (X Y : TangentSpace (𝓡 3) q) :=
  secondFundamentalFormAmbientAt (C.inducedLevelMetric s) g (C.levelSphereMap s) q X Y

/-- The ambient contribution to Gauss, with the scaling of the normalized level metric. -/
def levelAmbientCurvature (s : Ioi C.start) (q : S) (X Y Z W : TangentSpace (𝓡 3) q) : ℝ :=
  let dF := mfderiv (𝓡 3) I₄ (C.levelSphereMap s) q
  (4 * (s : ℝ))⁻¹ * metricRm04StandardAt g (C.levelSphereMap s q) (dF X) (dF Y) (dF Z) (dF W)

/-- The quadratic second-fundamental-form contribution to normalized Gauss curvature. -/
def levelShapeCurvature (s : Ioi C.start) (q : S) (X Y Z W : TangentSpace (𝓡 3) q) : ℝ :=
  let B := C.levelSecondFundamental s q
  let p := C.levelSphereMap s q
  (4 * (s : ℝ))⁻¹ * (g.inner p (B X W) (B Y Z) - g.inner p (B X Z) (B Y W))

/-- The exact Gauss equation, with the ambient and shape terms both in the original
soliton metric and all four input vectors in the fixed sphere. -/
theorem normalizedLevelMetric_gauss [T2Space M] (s : Ioi C.start) (q : S)
    (X Y Z W : TangentSpace (𝓡 3) q) :
    metricRm04StandardAt (C.normalizedLevelMetric s) q X Y Z W =
      C.levelAmbientCurvature s q X Y Z W + C.levelShapeCurvature s q X Y Z W := by
  have h := gauss_equation_of_inner_map (C.levelSphereMap_smooth s.prop)
    (fun q u v => (C.inducedLevelMetric_inner s q u v).symm) q X Y Z W
  rw [inducedLevelMetric, metricRmStandard_scale] at h
  unfold levelAmbientCurvature levelShapeCurvature levelSecondFundamental inducedLevelMetric
  dsimp only
  rw [← mul_add, ← add_sub_assoc, ← h]
  field_simp [(C.start_pos.trans s.prop).ne']

/-- Gauss passes to a fixed `C²` limit along any sequence of high levels. It suffices
to identify the rescaled tangential ambient curvature and the vanishing shape term.
The hypotheses concern components of those two extrinsic tensors on the actual levels. -/
theorem limit_curvature_one_of_gauss_limits [T2Space M]
    (s : ℕ → Ioi C.start) (L : SmoothRiemannianMetric (𝓡 3) S)
    (hL : MetricCPConvergenceOn univ 2 (fun n => C.normalizedLevelMetric (s n)) L L)
    (hambient : ∀ (q : S) (X Y : TangentSpace (𝓡 3) q),
      Tendsto (fun n => C.levelAmbientCurvature (s n) q X Y Y X) atTop
        (𝓝 (L.inner q X X * L.inner q Y Y - L.inner q X Y * L.inner q X Y)))
    (hshape : ∀ (q : S) (X Y : TangentSpace (𝓡 3) q),
      Tendsto (fun n => C.levelShapeCurvature (s n) q X Y Y X) atTop (𝓝 0)) :
    ∀ (q : S) (X Y : TangentSpace (𝓡 3) q),
      metricRm04StandardAt L q X Y Y X =
        L.inner q X X * L.inner q Y Y - L.inner q X Y * L.inner q X Y := by
  intro q X Y
  apply tendsto_nhds_unique (hL.tendsto_metricRm04StandardAt isCompact_univ (mem_univ q) X Y Y X)
  simpa only [C.normalizedLevelMetric_gauss, add_zero] using (hambient q X Y).add (hshape q X Y)

end BryantBlueprint.NormalEndChart
