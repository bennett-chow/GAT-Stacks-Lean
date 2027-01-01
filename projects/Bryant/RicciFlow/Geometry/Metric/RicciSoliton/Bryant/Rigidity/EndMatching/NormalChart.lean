/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Contracts

/-! # Common normal-flow chart for the spherical end

The Euclidean domain coordinate is x=sθ, where s is the positive soliton potential.
The last condition records the actual normal flow with the speed dictated by Hamilton
normalization. The initial angular identification is fixed throughout the chart.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The regular exterior data of the input spherical-end theorem, in transported angles. -/
structure NormalEndChart (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) where
  start : ℝ
  start_pos : 0 < start
  chart : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞
  source_eq : chart.source = {x | start < ‖x‖}
  target_eq : chart.target = {p | start < f p}
  potential_eq : ∀ x ∈ chart.source, f (chart x) = ‖x‖
  normal : ∀ x ∈ chart.source,
    mfderiv I₄ I₄ chart x (‖x‖⁻¹ • x) =
      (1 - metricScalarAt g (chart x))⁻¹ • gradFun g f (chart x)

namespace NormalEndChart

/-- A fixed ray in the fixed angular identification. -/
def north : Euc 4 := EuclideanSpace.single 0 (1 : ℝ)

@[simp] theorem norm_north : ‖north‖ = 1 := by simp [north, PiLp.norm_single]

/-- Tangent projection at a round unit angular direction. -/
def angularPart (θ v : Euc 4) : Euc 4 := v - inner ℝ θ v • θ

/-- The actual pulled-back angular metric on the original round sphere, evaluated on
the projections of two constant vectors. -/
def angularForm (C : NormalEndChart g f) (s : ℝ) (θ v w : Euc 4) : ℝ :=
  s ^ 2 * chartForm g C.chart (s • θ) (angularPart θ v) (angularPart θ w)

/-- Pointwise form of the spherical limit furnished in every fixed angular derivative order
by the input end theorem. The limit needed for integration is just its order-zero case. -/
def RoundLimit (C : NormalEndChart g f) : Prop :=
  ∀ θ : Euc 4, ‖θ‖ = 1 → ∀ v w : Euc 4,
    Tendsto (fun s => C.angularForm s θ v w / (4 * s)) atTop
      (𝓝 (inner ℝ (angularPart θ v) (angularPart θ w)))

/-- Actual scalar curvature along the normal-flow ray through the fixed angular basepoint. -/
def rayScalar (C : NormalEndChart g f) (s : ℝ) : ℝ := metricScalarAt g (C.chart (s • north))

theorem ray_mem (C : NormalEndChart g f) {s : ℝ} (hs : C.start < s) {θ : Euc 4}
    (hθ : ‖θ‖ = 1) : s • θ ∈ C.chart.source := by
  rw [C.source_eq]
  change C.start < ‖s • θ‖
  simpa [norm_smul, hθ, abs_of_pos (C.start_pos.trans hs)] using hs

theorem potential_ray (C : NormalEndChart g f) {s : ℝ} (hs : C.start < s) {θ : Euc 4}
    (hθ : ‖θ‖ = 1) : f (C.chart (s • θ)) = s := by
  simpa [norm_smul, hθ, abs_of_pos (C.start_pos.trans hs)] using
    C.potential_eq (s • θ) (C.ray_mem hs hθ)

end NormalEndChart
end BryantBlueprint
