/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalClockFootpointWindow
import RicciFlow.Bamler.MetricFlow.ChartRealization

/-! # Spatial packing balls retain the same earlier kernel localization -/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.Closing

/-- The ambient distance bound for the genuine native slice metric and the
same-time kernel contraction control EVERY point of a native slice ball. -/
theorem common_past_kernel_cost_lt_of_native_sliceBall {I : Set ℝ}
    (F : MetricFlow.{u} I) (ord : I.OrdConnected) (nontriv : I.Nontrivial)
    (compat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (a t : I) (hat : a ≤ t) (x y : F.Slice t)
    (rx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart)
    (ry : (⟨t, y⟩ : F.SpaceTime) ∈ F.regularPart) {d : ℝ}
    (member : (⟨⟨t, y⟩, ry⟩ : F.regularPart) ∈
      (F.regularPartSpacetime ord nontriv compat).sliceBall ⟨⟨t, x⟩, rx⟩ d) :
    wassersteinOnePrimal (F.kernelProbability a t hat x) (F.kernelProbability a t hat y) <
      ENNReal.ofReal d := by
  exact (F.wassersteinOnePrimal_kernel_le_edist a t hat x y).trans_lt
    ((edist_le_sliceEDist_regularPartSpacetime ord nontriv compat x y rx ry).trans_lt member.2)

/-- Combine the actual short-clock cost and a whole native slice ball,
keeping the SAME earlier reference row. The enlargement is A+B+d. -/
theorem common_base_clock_sliceBall_transport_lt {I : Set ℝ}
    (F : MetricFlow.{u} I) (ord : I.OrdConnected) (nontriv : I.Nontrivial)
    (compat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (a t q : I) (hat : a ≤ t) (haq : a ≤ q)
    (reference : ProbabilityMeasure (F.Slice a)) (z : F.Slice t) (y x : F.Slice q)
    (ry : (⟨q, y⟩ : F.SpaceTime) ∈ F.regularPart)
    (rx : (⟨q, x⟩ : F.SpaceTime) ∈ F.regularPart) {A : ℝ≥0} {B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d)
    (inside : wassersteinOnePrimal reference (F.kernelProbability a t hat z) < A)
    (clock : wassersteinOnePrimal (F.kernelProbability a t hat z)
      (F.kernelProbability a q haq y) ≤ ENNReal.ofReal B)
    (member : (⟨⟨q, x⟩, rx⟩ : F.regularPart) ∈
      (F.regularPartSpacetime ord nontriv compat).sliceBall ⟨⟨q, y⟩, ry⟩ d) :
    wassersteinOnePrimal reference (F.kernelProbability a q haq x) <
      ENNReal.ofReal ((A : ℝ) + B + d) := by
  have temporal := common_base_window_transport_lt F a t q hat haq reference z y hB inside clock
  have spatial := common_past_kernel_cost_lt_of_native_sliceBall
    F ord nontriv compat a q haq y x ry rx member
  calc
    _ ≤ wassersteinOnePrimal reference (F.kernelProbability a q haq y) +
        wassersteinOnePrimal (F.kernelProbability a q haq y) (F.kernelProbability a q haq x) :=
      wassersteinOnePrimal_triangle _ _ _
    _ < ENNReal.ofReal ((A : ℝ)+B) + ENNReal.ofReal d := ENNReal.add_lt_add temporal spatial
    _ = _ := (ENNReal.ofReal_add (add_nonneg A.coe_nonneg hB) hd).symm

namespace ClosedPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The whole fixed-slice native ball around the transported footpoint is in
one enlarged ORIGINAL terminal-pole window. All radii are fixed before its points. -/
theorem original_terminal_window_contains_clock_sliceBall
    (full : Q.times = Iic h)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)
    (ord : (P.originalOpenPairs none).times.OrdConnected)
    (nontriv : (P.originalOpenPairs none).times.Nontrivial)
    (compat : ∀ φ ψ : (P.originalOpenPairs none).flow.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (a t q : (P.originalOpenPairs none).times) (hat : a ≤ t) (haq : a ≤ q)
    (z : (P.originalOpenPairs none).flow.Slice t)
    (y : (P.originalOpenPairs none).flow.Slice q)
    (ry : (⟨q, y⟩ : (P.originalOpenPairs none).flow.SpaceTime) ∈
      (P.originalOpenPairs none).flow.regularPart) {A : ℝ≥0} {B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d)
    (inside : (⟨⟨t, t.2.1⟩, z⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
      closedPastPoleCoverWindow Q full p ⟨a, a.2.1⟩ A)
    (clock : wassersteinOnePrimal
      ((P.originalOpenPairs none).flow.kernelProbability a t hat z)
      ((P.originalOpenPairs none).flow.kernelProbability a q haq y) ≤ ENNReal.ofReal B) :
    ∀ (x : (P.originalOpenPairs none).flow.Slice q)
      (rx : (⟨q, x⟩ : (P.originalOpenPairs none).flow.SpaceTime) ∈
        (P.originalOpenPairs none).flow.regularPart),
      (⟨⟨q, x⟩, rx⟩ : (P.originalOpenPairs none).flow.regularPart) ∈
        ((P.originalOpenPairs none).flow.regularPartSpacetime ord nontriv compat).sliceBall
          ⟨⟨q, y⟩, ry⟩ d →
      (⟨⟨q, q.2.1⟩, x⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
        closedPastPoleCoverWindow Q full p ⟨a, a.2.1⟩ (A + ⟨B+d, add_nonneg hB hd⟩) := by
  intro x rx member
  let F := (P.originalOpenPairs none).flow
  let aQ : Q.times := ⟨a, a.2.2⟩
  let hQ : Q.times := ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩
  let reference : ProbabilityMeasure (F.Slice a) := Q.flow.kernelProbability aQ hQ
    (show (a : ℝ) ≤ h from a.2.1.le) p
  obtain ⟨_, start⟩ := inside
  have bound := common_base_clock_sliceBall_transport_lt F ord nontriv compat a t q hat haq
    reference z y x ry rx hB hd start clock member
  refine ⟨haq, ?_⟩
  rw [add_assoc, ENNReal.ofReal_eq_coe_nnreal
    (add_nonneg A.coe_nonneg (add_nonneg hB hd))] at bound
  exact bound

end ClosedPresentation
end RicciFlow.VolumeDichotomy.Closing
