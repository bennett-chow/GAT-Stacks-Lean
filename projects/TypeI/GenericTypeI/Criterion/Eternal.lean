module

public import GenericTypeI.Criterion.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.FiniteTime.Solution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarPositive

/-!
# The eternal interval and the compact-limit exclusion

This file formalizes the **compact-limit exclusion** used in the proof of Theorem
`thm:criterion`(1) (`paper/generic-type-i.tex`, lines 400-402): an eternal complete Ricci flow
whose ancient part is a three-dimensional `κ`-solution cannot live on a compact manifold.

The argument is the manuscript's: the scalar curvature of the ancient `κ`-solution is strictly
positive at time zero (`ancientKappa_scalar_pos`), so on a compact manifold its minimum `m(0)`
is positive; Hamilton's barrier `m' ≥ (2/3) m²` then bounds the forward existence time by
`3/(2 m(0))` (`flow_end_le`, which packages the barrier and the finite-extinction argument),
contradicting eternality.

This module has no dependency on the rest of the packet, so it can be imported by the files
that prove the cylinder exclusion and by `Part1`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Criterion (E3 I3)

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

universe u

/-- The time interval `(-∞,∞)` of an eternal solution. -/
def allTimeInterval : RealTimeInterval :=
  RealTimeInterval.ofEndpoints TimeEndpoint.negInf TimeEndpoint.posInf false false 0
    (by simp [TimeEndpoint.lowerMem, TimeEndpoint.upperMem])

@[simp] theorem allTimeInterval_carrier : allTimeInterval.carrier = Set.univ := by
  ext t
  simp [allTimeInterval, RealTimeInterval.ofEndpoints, TimeEndpoint.lowerMem,
    TimeEndpoint.upperMem]

@[simp] theorem allTimeInterval_regular : allTimeInterval.regular = Set.univ := by
  ext t
  simp [allTimeInterval, RealTimeInterval.ofEndpoints, TimeEndpoint.lowerLt,
    TimeEndpoint.upperLt]

/-- The ancient part `(-∞,0]` of an eternal flow, as pointed flow data. -/
def ancientPart {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N]
    [T2Space N] [SigmaCompactSpace N] (G : ℝ → SmoothRiemannianMetric I3 N) (p : N)
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := N) allTimeInterval)) :
    PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval where
  M := N
  basepoint := p
  S := { base.metric := G }
  isSolution := by
    refine isSolutionOn_timeRestrict hG ?_ ?_
    · intro t _
      rw [allTimeInterval_carrier]
      exact Set.mem_univ t
    · intro t _
      rw [allTimeInterval_regular]
      exact Set.mem_univ t

/-- The scalar curvature of a smooth metric is continuous in space. -/
theorem continuous_metricScalarAt_general {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold I3 ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I3 N) :
    Continuous (fun x : N => metricScalarAt (I := I3) (M := N) g x) :=
  (metricScalar_smooth (I := I3) (M := N) g).continuous

/-- **Compact-limit exclusion** (`paper/generic-type-i.tex`, lines 400-402).

An eternal Ricci flow on a closed three-manifold whose scalar curvature is strictly positive
at time zero is impossible.  On a compact manifold the scalar minimum `m(0) = c₀` is positive,
and Hamilton's barrier `m' ≥ (2/3) m²` bounds the forward existence time by `3/(2c₀)`
(`flow_end_le`), contradicting eternality.  The minimum of the time-zero scalar curvature on the
compact manifold is supplied by `continuous_metricScalarAt_general`, which derives the
continuity of a smooth metric's scalar curvature. -/
theorem no_compact_eternal_of_scalar_pos
    {N : Type u} [TopologicalSpace N] [charted : ChartedSpace E3 N]
    [smooth : IsManifold I3 ∞ N] [_sigmaCompact : SigmaCompactSpace N] [t2 : T2Space N]
    [hcomp : CompactSpace N] [ne : Nonempty N]
    (G : ℝ → SmoothRiemannianMetric I3 N)
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := N) allTimeInterval))
    (hpos : ∀ x : N, 0 < metricScalarAt (I := I3) (M := N) (G 0) x) : False := by
  have hcont : Continuous (fun x : N => metricScalarAt (I := I3) (M := N) (G 0) x) :=
    continuous_metricScalarAt_general (G 0)
  obtain ⟨x0, -, hx0⟩ :=
    isCompact_univ.exists_isMinOn (Set.univ_nonempty) hcont.continuousOn
  have hmin' : InitialScalarMinimum (M := N)
      (fun _t x => metricScalarAt (I := I3) (M := N) (G 0) x)
      (metricScalarAt (I := I3) (M := N) (G 0) x0) :=
    initialScalarMinimum_of_isMinOn _ rfl hx0
  have hc0 : 0 < metricScalarAt (I := I3) (M := N) (G 0) x0 := hpos x0
  have hle : ∀ T : ℝ, 0 < T → T ≤ 3 / (2 * metricScalarAt (I := I3) (M := N) (G 0) x0) := by
    intro T hTpos
    exact flow_end_le (I := I3) (M := N) (G 0) (by simp) hpos hTpos hmin'
      (({ base.metric := G } : SolutionOn (I := I3) (M := N) allTimeInterval).timeRestrict
        (RealTimeInterval.closedOpen 0 T hTpos))
      (by
        refine isSolutionOn_timeRestrict hG ?_ ?_
        · intro t _
          rw [allTimeInterval_carrier]
          exact Set.mem_univ t
        · intro t _
          rw [allTimeInterval_regular]
          exact Set.mem_univ t)
      rfl
  have h3 : 0 < 3 / (2 * metricScalarAt (I := I3) (M := N) (G 0) x0) + 1 := by positivity
  have hbig := hle (3 / (2 * metricScalarAt (I := I3) (M := N) (G 0) x0) + 1) h3
  linarith

/-- **Compact-limit exclusion in the form used by the proof of `thm:criterion`(1)**
(`paper/generic-type-i.tex`, lines 400-402): an eternal flow whose ancient part `(-∞,0]` is a
three-dimensional `κ`-solution cannot live on a closed manifold.  The positivity of the scalar
curvature at time zero is `ancientKappa_scalar_pos`; the continuity of the time-zero scalar slice
(needed for the minimum on the compact manifold) is derived from smoothness. -/
theorem no_compact_eternal_ancientKappa
    {N : Type u} [TopologicalSpace N] [charted : ChartedSpace E3 N]
    [smooth : IsManifold I3 ∞ N] [_sigmaCompact : SigmaCompactSpace N] [t2 : T2Space N]
    [hcomp : CompactSpace N] [ne : Nonempty N]
    (G : ℝ → SmoothRiemannianMetric I3 N) (p : N)
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := N) allTimeInterval))
    (hancient : ∃ κ : ℝ, IsAncientKappaSolution (I := I3) κ (ancientPart G p hG)) : False :=
  no_compact_eternal_of_scalar_pos G hG fun x => by
    obtain ⟨κ, hκ⟩ := hancient
    have h := ancientKappa_scalar_pos (F := ancientPart G p hG) hκ (t := 0) le_rfl x
    simpa [ancientPart, SolutionOn.scalar, SolutionFamily.scalar] using h


/-- The compact-limit exclusion specialized to the model space `E3` (the limit manifold of the
rescaled flows).  This form is used in `Criterion/Part1.lean`, where the general statement's
`ChartedSpace E3 E3` instance is not found by typeclass inference. -/
theorem no_compact_e3_of_ancientKappa
    (G : ℝ → SmoothRiemannianMetric I3 E3) (p : E3)
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := E3) allTimeInterval))
    (hancient : ∃ κ : ℝ, IsAncientKappaSolution (I := I3) κ (ancientPart G p hG))
    (hcompact : CompactSpace E3) : False :=
  no_compact_eternal_ancientKappa (N := E3) (hcomp := hcompact) G p hG hancient

end GenericTypeI
