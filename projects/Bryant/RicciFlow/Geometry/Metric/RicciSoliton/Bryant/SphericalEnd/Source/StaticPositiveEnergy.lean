/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticSmoothModel

/-! # Positive Hamilton normalization from the weak cylindrical tangent -/
open Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold
noncomputable section
namespace BryantBlueprint.SmoothCylindricalModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The Hamilton scaling constant is strictly positive, even when a critical
point and the strong cylindrical limit have not yet been constructed. -/
theorem exists_positive_hamiltonEnergy (H : SmoothCylindricalModel g f) :
    ∃ C > 0, ∀ x, hamiltonEnergy g f x = C := by
  let _ := H.connected
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  obtain ⟨C, hC, h, hb⟩ := H.exists_energy_and_gradient_bound
  refine ⟨C, ?_, h⟩
  by_contra! hle
  have h0 : C = 0 := le_antisymm hle hC
  have hgrad : gradFun g f o = 0 := by
    by_contra ho
    exact (not_lt_of_ge ((hb o).trans hle)) (g.pos o _ ho)
  have hs := H.scalar_pos_of_critical hgrad o
  have he := h o
  simp only [hamiltonEnergy, normGradSqFun, hgrad, map_zero, add_zero, h0] at he
  exact hs.ne' he

end BryantBlueprint.SmoothCylindricalModel
