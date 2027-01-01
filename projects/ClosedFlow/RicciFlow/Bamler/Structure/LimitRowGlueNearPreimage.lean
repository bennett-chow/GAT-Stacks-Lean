/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueNearPreimageLift
import RicciFlow.Bamler.Structure.LimitRowGlueNearPreimagePiece
import RicciFlow.Bamler.Structure.LimitRowStarSliceBall

/-! # Near same-time preimages of the local maps of an atlas

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a) and Claim 9.21.1), gluing of the chartwise maps.

`limitRowGlueNearPreimage_of_local` proves `LimitRowGlueNearPreimageStatement E`
(`LimitRowGlueTransitionC0Piece.lean`) over the local child
`LimitRowGlueNearPreimageLocalStatement E` (`LimitRowGlueNearPreimagePiece.lean`).

*Proof.* Slice balls (`limitRowStarSliceBall`, twice) give compacta
`K ⊆ interior K₁ ⊆ K₁ ⊆ interior K₂ ⊆ K₂ ⊆ W_α` and `ε > 0` such that same-time points at
`d_t`-distance `< ε` from `K` lie in `K₁`. Put `r = min(ε, δ) / 4`. For large `k`, `close` gives
`d_{g_k}(ψ^α_k x, ψ^β_k x) < r` on `K`, and the child gives local `2`-Lipschitz inverses on
`K₂` about a compact set containing `ψ^α_k((K₁)_t)`. Transporting `x` along a `g_k`-path of
length `< r` from `ψ^α_k x` to `ψ^β_k x` (`exists_rel_le_mul_of_riemannianEDistOf_lt`, with
`A = (K₁)_t`, `ρ = ε` and `2r < ε`) gives `z` with `ψ^α_k(t, z) = ψ^β_k x` and
`d_t(x, z) ≤ 2r < δ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Near same-time preimages over the local child.** See the module docstring. -/
theorem limitRowGlueNearPreimage_of_local
    (hloc : LimitRowGlueNearPreimageLocalStatement.{u} E) :
    LimitRowGlueNearPreimageStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β K hK hKW δ hδ
  have hKα : K ⊆ A.dom α := fun x hx => (hKW hx).1
  obtain ⟨K₁, hK₁, hKK₁, hK₁W, ε, hε, hball⟩ := limitRowStarSliceBall (E := E) Y Z hlim φ R C
    hZ a M hlt hS hI hIn hcompat K (A.dom α) hK (A.dom_open α) hKα (A.dom_subset α)
  obtain ⟨K₂, hK₂, hK₁K₂, hK₂W, -⟩ := limitRowStarSliceBall (E := E) Y Z hlim φ R C
    hZ a M hlt hS hI hIn hcompat K₁ (A.dom α) hK₁ (A.dom_open α) hK₁W (A.dom_subset α)
  have hr : 0 < min ε δ / 4 := div_pos (lt_min hε hδ) (by norm_num)
  have h2r : 2 * (min ε δ / 4) < min ε δ := by linarith [lt_min hε hδ]
  have h2rε : 2 * (min ε δ / 4) < ε := h2r.trans_le (min_le_left _ _)
  have h2rδ : 2 * (min ε δ / 4) < δ := h2r.trans_le (min_le_right _ _)
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (min ε δ / 4) = ENNReal.ofReal (2 * (min ε δ / 4)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  filter_upwards [A.close α β K hK hKW _ hr, hloc Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
    κ hκ A α K₁ K₂ hK₁ hK₂ hK₁K₂ hK₂W] with k hclose hlocal x hx
  obtain ⟨S, hSc, hKS, hNloc⟩ := hlocal x.time
  have hxK₂ : (⟨x.time, x.point⟩ : R.flow.SpaceTime) ∈ K₂ :=
    interior_subset (hK₁K₂ (interior_subset (hKK₁ hx)))
  obtain ⟨b, ⟨-, hbmap⟩, hDb⟩ := exists_rel_le_mul_of_riemannianEDistOf_lt
    ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + x.time))
    (fun z₁ z₂ : R.flow.Slice x.time => edist z₁ z₂) (fun _ _ _ => edist_triangle _ _ _)
    (fun z w => (⟨x.time, z⟩ : R.flow.SpaceTime) ∈ K₂ ∧ A.map α k ⟨x.time, z⟩ = w)
    (A := {z | (⟨x.time, z⟩ : R.flow.SpaceTime) ∈ K₁}) hSc
    (fun z hz w hw => hw.2 ▸ hKS z hz) (L := 2)
    (fun w hw => by
      obtain ⟨N, hNo, hwN, hN⟩ := hNloc w hw
      refine ⟨N, hNo, hwN, fun w₁ h₁ w₂ h₂ z₁ hz₁ => ?_⟩
      obtain ⟨z₂, hz₂, hz₂', hd⟩ := hN w₁ h₁ w₂ h₂ z₁ hz₁.1 hz₁.2
      exact ⟨z₂, ⟨hz₂, hz₂'⟩, hd⟩)
    (a₀ := x.point) (ρ := ENNReal.ofReal ε)
    (fun z hz => hball x hx z (by
      rw [dist_comm]
      exact edist_lt_ofReal.1 hz))
    (edist_self _) (z₁ := A.map α k x) (z₂ := A.map β k x) ⟨hxK₂, rfl⟩ (hclose x hx)
    (by
      rw [h2]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 h2rε)
  refine ⟨b, ?_, hbmap⟩
  rw [dist_comm, ← edist_lt_ofReal]
  rw [h2] at hDb
  exact hDb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).2 h2rδ)

end RicciFlow.Bamler.Structure
