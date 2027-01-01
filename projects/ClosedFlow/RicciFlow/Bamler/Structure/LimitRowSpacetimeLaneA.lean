/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeSlice
import RicciFlow.Bamler.Structure.RegularPartSpacetimeAlong

/-! # Lane A's space-time statement from the glued maps

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

`limitRowSpacetimeConvergenceAlong_of_spacetime`: Lane A's frozen
`LimitRowSpacetimeConvergenceAlongStatement E` (`RegularPartSpacetimeAlong.lean`) follows from
the draft core `LimitRowSpacetimeAlongStatement E` with no children: clause (A) is
`LimitRowSpacetimeMaps.sliceConvergence`, (J1) is `joint_metric` and (J2) is `density_joint`
with `vinf = lrstChartFun c v^∞`, both on the smaller open set of a chart lying in `ℛ*`.

The converse does not hold through the maps: a family `ψ` satisfying Lane A's statement need
not be injective across charts, and its kernel limits `vinf` are not tied to `ν^∞` (on a static
flat limit, composing true maps with a translation of the limit keeps (A), (J1) and (J2) and
changes `ν^∞(K)`), so clause (B) of `LimitRowSliceAlongStatement E` is not a consequence of
Lane A's statement through its own maps.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lane A's space-time statement from the draft space-time core** (no children). -/
theorem limitRowSpacetimeConvergenceAlong_of_spacetime
    (hcore : LimitRowSpacetimeAlongStatement.{u} E) :
    LimitRowSpacetimeConvergenceAlongStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨D⟩ := hcore Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  refine ⟨D.map, fun c s hs hsw hpts => ?_, fun c hcw hpts => ?_⟩
  · have hpts' : ∀ y : c.Carrier, c.toSpaceTime (y, ⟨s, hs⟩) ∈
        limitRowStar Z φ R C M a hI hIn hcompat := fun y => ⟨hsw, hpts y⟩
    exact ⟨fun ⟨y⟩ => D.dim_eq c (y, ⟨s, hs⟩) (hpts' y),
      D.sliceConvergence c s hs hpts', fun k y => rfl⟩
  · refine ⟨lrstChartFun c D.densityLimit, fun c' hc' => ⟨?_, ?_⟩⟩
    · intro K hK hKU p
      refine D.joint_metric c c' hc' K hK (fun q hq => ?_) p
      exact ⟨(hKU hq).1, (hKU hq).2, fun h => ⟨hcw h, hpts q.1 h (c'.symm q.2.1)⟩⟩
    · intro K hK hKU p
      refine D.density_joint c c' hc' K hK (fun q hq => ?_) p
      exact ⟨(hKU hq).1, (hKU hq).2, fun h => ⟨hcw h, hpts q.1 h (c'.symm q.2)⟩⟩

end RicciFlow.Bamler.Structure
