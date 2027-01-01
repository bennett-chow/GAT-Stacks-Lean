/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ParallelLevelTubeFiberProof
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # The small balls of the parallel level tube are relatively compact

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142
("complete").

This file proves `ParallelLevelTubeBallStatement` (`ParallelLevelTubeChildren.lean`) outright
(`parallelLevelTubeBall`). Let `z` be a zero of `f` in the tube `U`. By
`ParallelLevelTube.mem_levelComponent_of_edist_lt` (`ParallelLevelTubeFiberProof.lean`), `z ∈ Σ`.
Since `d_M ≤ d_U` (`riemannianEDistOf_le_restrictOpen`), the image in `M` of the `U`-ball
`B_U(z, ρ/8)` lies in the closed ball `{d_M(z, ·) ≤ ρ/8}`, which is closed, contained in
`B_M(z, ρ)` (relatively compact by hypothesis) and in `U` (it is within `ρ/4` of `z ∈ Σ`). So the
`M`-closure `K` of that image is compact and lies in `U`, and the closure of `B_U(z, ρ/8)` in `U`
is the preimage of `K` (`Topology.IsEmbedding.closure_eq_preimage_closure_image`), compact by
`Subtype.isCompact_iff`.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

open ParallelLevelTube

/-- **Child 7a-3(ii-a-3) proved** (generic Riemannian; Bamler III arXiv:2009.03243v2 line 7142):
the `ρ/8`-balls of the tube `U` (intrinsic distance) about zeros of `f` have compact closure in
`U`. -/
theorem parallelLevelTubeBall : ParallelLevelTubeBallStatement.{u} := by
  intro d k _ M _ _ _ _ _ g f hsm hON _ x₀ _ ρ hρ hcb U hU z hz
  have hzU : (z : M) ∈ (U : Set M) := z.2
  rw [hU] at hzU
  obtain ⟨x, hx, hxz⟩ := hzU
  have hzS : (z : M) ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀ :=
    mem_levelComponent_of_edist_lt hsm hON hρ hcb hx hz hxz
  have h84 : ENNReal.ofReal (ρ / 8) < ENNReal.ofReal (ρ / 4) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have h8 : ENNReal.ofReal (ρ / 8) < ENNReal.ofReal ρ :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  let K : Set M := closure (((↑) : U → M) '' riemannianBallOf (g.restrictOpen U) z (ρ / 8))
  have hKsub : K ⊆ riemannianClosedBallOf g (z : M) (ρ / 8) := by
    refine closure_minimal ?_
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf g (z : M) _)
    rintro _ ⟨y, hy, rfl⟩
    have hy' : riemannianEDistOf (g.restrictOpen U) z y < ENNReal.ofReal (ρ / 8) := hy
    exact (riemannianEDistOf_le_restrictOpen g U z y).trans hy'.le
  have hKU : K ⊆ Set.range ((↑) : U → M) := by
    intro y hy
    have hy' : riemannianEDistOf g (z : M) y ≤ ENNReal.ofReal (ρ / 8) := hKsub hy
    have hyU : y ∈ (U : Set M) := by
      rw [hU]
      exact ⟨z, hzS, lt_of_le_of_lt hy' h84⟩
    exact ⟨⟨y, hyU⟩, rfl⟩
  have hKc : IsCompact K := by
    refine (hcb (z : M) hzS).of_isClosed_subset isClosed_closure ?_
    intro y hy
    exact subset_closure (lt_of_le_of_lt (hKsub hy) h8)
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, Subtype.isCompact_iff,
    image_preimage_eq_of_subset hKU]
  exact hKc

end RicciFlow.Bamler.Structure
