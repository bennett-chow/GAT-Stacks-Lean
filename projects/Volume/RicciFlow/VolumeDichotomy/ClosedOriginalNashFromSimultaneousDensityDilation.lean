/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalNashOnCommonTrajectories

/-! # The exact simultaneous-clock input to the original pointed Nash consumer

This adapter converts inverse-square ordinary and distinguished density laws
on the same original trajectories into the lag normalization required by the
consumer. Producing those two geometric laws remains a separate obligation.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf

set_option backward.isDefEq.respectTransparency false in
/-- The same positive scale acts on both the ordinary terminal-pole clock
and the earlier sample clock. Thus both strictly positive heat lags have the
same scale ratio, and the two actual density dilation laws give the exact
inputs of the original full-measure Nash theorem. -/
theorem original_pointed_nash_eq_of_common_simultaneous_density_dilation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (full : Q.times = Iic h) (p q : (P.originalOpenPairs none).flow.SpaceTime)
    (s t : (P.originalOpenPairs none).times) (sp : (s : ℝ) < p.time)
    {r : ℝ} (positive : 0 < r)
    (poleClock : (q.time : ℝ) = r * (p.time : ℝ))
    (sampleClock : (t : ℝ) = r * (s : ℝ))
    {U : Type*} [MeasurableSpace U] (law : Measure U)
    (e : U → SliceManifold (P.originalOpenPairs none).flow s 4)
    (j : U → SliceManifold (P.originalOpenPairs none).flow t 4)
    (me : Measurable e) (mj : Measurable j) :
    let S := P.originalOpenPairs none
    let ord : S.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    let i := SliceManifold.toSlice (F := S.flow) (n := 4) s.2
    let l := SliceManifold.toSlice (F := S.flow) (n := 4) t.2
    let k (x : S.flow.Slice s) := S.flow.regularPartHeatKernel p ⟨s,x⟩
    let v (y : S.flow.Slice t) := S.flow.regularPartHeatKernel q ⟨t,y⟩
    let d := nonterminalDensity ord S.conjugate
    law.map (i ∘ e) = (S.conjugate.probability s : Measure _) →
    law.map (l ∘ j) = (S.conjugate.probability t : Measure _) →
    (∀ᵐ x ∂law, k (i (e x)) = r^2*v (l (j x))) →
    (∀ᵐ x ∂law, d (e x : S.flow.regularPart) = r^2*d (j x : S.flow.regularPart)) →
    ambientPointedNashBefore Q full (P.originalOpenPoint none p) ⟨s,sp⟩ =
      ambientPointedNashBefore Q full (P.originalOpenPoint none q) ⟨t, by
        change (t : ℝ) < (q.time : ℝ)
        rw [poleClock, sampleClock]
        exact mul_lt_mul_of_pos_left sp positive⟩ := by
  intro S ord i l k v d source target ordinary distinguished
  let a := 4*Real.pi*((p.time : ℝ)-s)
  let b := 4*Real.pi*((q.time : ℝ)-t)
  have tq : (t : ℝ) < q.time := by
    rw [poleClock, sampleClock]
    exact mul_lt_mul_of_pos_left sp positive
  have scaledLag : b = r*a := by
    dsimp only [a, b]
    rw [poleClock, sampleClock]
    ring
  apply P.original_pointed_nash_eq_on_common_full_measure_trajectories
    full p q s t sp tq law e j me mj source target
  · filter_upwards [ordinary] with x hx
    change a^2*k (i (e x)) = b^2*v (l (j x))
    rw [hx, scaledLag]
    ring
  · filter_upwards [distinguished] with x hx
    change a^2*d (e x : S.flow.regularPart) = b^2*d (j x : S.flow.regularPart)
    rw [hx, scaledLag]
    ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
