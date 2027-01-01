/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
/-
Adapted from the ScalarNoncollapse module in
DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood.
at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342, Apache-2.0.
Modification: use the proved four-dimensional entropy bound.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarNoncollapse
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.SpanFour

/-!
# Scalar-curvature noncollapsing in dimension four

The theorem applies to finite-time smooth Ricci flows on closed connected four-manifolds.
It does not assume a curvature bound uniform up to the singular time.
-/

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Finite-time scalar-curvature noncollapsing on closed four-manifolds. -/
theorem strongScalarNoLocalCollapsing_four
    [T2Space (TangentBundle I M)]
    {omega : Real} (h0omega : 0 < omega)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 omega h0omega))
    (hS : IsSolutionOn (I := I) S) (hDim : Module.finrank Real E = 4)
    {rho : Real} (hrho : 0 < rho) : StrongScalarNoLocalCollapsing S rho := by
  apply strongScalarNoLocalCollapsing_of_lowerW h0omega S hS.smoothMetric hrho
  intro a ha
  let tauMax : Real := rho ^ 2 + (omega - a) + 1
  obtain ⟨L, hL⟩ := w_span_uniform_four (I := I) (M := M) S hS hDim
    (a₀ := a / 2) (tauMax := tauMax) (half_lt_self ha)
  refine ⟨L, ?_⟩
  intro t hta theta htheta hthetarho v hv hpos hmass
  have htomega : (t : Real) < omega := t.2.2
  let b : Real := ((t : Real) + omega) / 2
  have htb : (t : Real) ≤ b := by dsimp only [b]; linarith
  have hbomega : b < omega := by dsimp only [b]; linarith
  have hreg : Set.Icc (a / 2) b ⊆
      (RealTimeInterval.closedOpen 0 omega h0omega).regular := by
    intro s hs
    exact ⟨(half_pos ha).trans_le hs.1, hs.2.trans_lt hbomega⟩
  have hbudget : theta + ((t : Real) - a) < tauMax := by
    dsimp only [tauMax]
    linarith
  exact hL (hta.trans htb) hreg (t : Real) ⟨hta, htb⟩ htheta hbudget hv hpos hmass

end DifferentialGeometry.PDE.RicciFlow.Perelman
