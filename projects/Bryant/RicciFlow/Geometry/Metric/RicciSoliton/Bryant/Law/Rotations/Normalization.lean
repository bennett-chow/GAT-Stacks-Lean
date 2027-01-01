/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Source

/-! # Normalized soliton equations at the scale in the spherical-end contract -/

noncomputable section
open Set Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The infinitesimal rotation of any two vectors is skew-adjoint. -/
theorem planeGenerator_skew (u v a b : Euc 4) :
    ⟪planeGenerator u v a, b⟫_ℝ + ⟪a, planeGenerator u v b⟫_ℝ = 0 := by
  simp only [planeGenerator_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm a u, real_inner_comm a v]
  ring

/-- Normalization works for every specified minimizer and Hamilton constant
in the source contract, including when the minimizer is nonunique. -/
theorem SmoothCylindricalModel.normalized_at (H : SmoothCylindricalModel g f)
    (G : SmoothSphericalEndInput g f) (p : M) (C : ℝ) (hC : 0 < C)
    (hp : ∀ x, f p ≤ f x) (he : ∀ x, hamiltonEnergy g f x = C) :
    NormalizedSmoothSoliton (scaleMetric C hC g) (f - ContMDiffMap.const (f p)) := by
  obtain ⟨q,D,hD,hq,hE,hs,_⟩ := H.normalize_with_end G
  obtain rfl : D = C := (hE p).symm.trans (he p)
  rwa [le_antisymm (hp q) (hq p)]

end BryantBlueprint
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The normalized orbifold soliton equations and properness are independent
of the choice of potential minimizer. -/
theorem CylindricalModel.normalized_at (H : CylindricalModel g f)
    (G : SphericalEndInput g f) (p : X) (C : ℝ) (hC : 0 < C)
    (hp : ∀ x, f p ≤ f x) (he : ∀ x, g.scalar x + g.energy f x = C) :
    SolitonEquations (g.rescale C hC) (f.subConstant (f p)) ∧
      IsProperMap (f.subConstant (f p) : X → ℝ) := by
  obtain ⟨q,D,hD,hq,hE,hs,hpr,_⟩ := H.normalize_with_end G
  obtain rfl : D = C := (hE p).symm.trans (he p)
  rw [le_antisymm (hp q) (hq p)]
  exact ⟨hs,hpr⟩

end BryantOrbifold
