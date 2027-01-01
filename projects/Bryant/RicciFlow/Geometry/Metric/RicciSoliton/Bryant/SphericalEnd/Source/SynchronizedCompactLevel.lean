/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BufferedCenteredCompactLink
import DifferentialGeometry.Geometry.Metric.Convergence.Restriction

/-! # Keeping marked compact levels on a synchronized sequence of physical scales -/
noncomputable section
open Set Filter Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SmoothCylindricalModel.AnchoredBlowdownStage
open SphericalEnd
universe u
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    {H : SmoothCylindricalModel g f} {x : ℕ → M} {d : ℕ → ℝ} {hd : ∀ n, 0 < d n}
    {α : RoundLink}

/-- Realize the compact link at every synchronized physical index. The selected
embeddings retain their marks, their exact level, smooth convergence and the
original ambient parabolic buffer. -/
def BufferedCompactLevelLimit.selected (L : BufferedCompactLevelLimit H x d hd α)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : BufferedCompactLevelLimit H
      (fun n => x (L.index (σ n))) (fun n => d (L.index (σ n)))
      (fun n => hd (L.index (σ n))) α where
  index := id
  increasing := strictMono_id
  map n := L.map (σ n)
  embedding n := L.embedding (σ n)
  marked n := L.marked (σ n)
  level n := L.level (σ n)
  regular n := L.regular (σ n)
  limitMetric := L.limitMetric
  convergence := L.convergence.comp_subseq hσ
  curvature := by
    obtain ⟨δ,hδ,C,hC⟩ := L.curvature
    exact ⟨δ,hδ,C,fun j => hσ.tendsto_atTop.eventually (hC j)⟩

end BryantBlueprint.SmoothCylindricalModel.AnchoredBlowdownStage
