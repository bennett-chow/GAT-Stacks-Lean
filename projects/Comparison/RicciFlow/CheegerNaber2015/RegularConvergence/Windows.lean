/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.Collision

/-! Relatively compact parameter regions for a single inverse on a regular compact set. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
  {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
local notation "E" => Coordinates n
namespace RegularChartFamily
variable (C : RegularChartFamily J N M g)

def compactWindow (L : Set N) (j : J) : Set E :=
  closedBall 0 (C.inner j) ∩ C.model j ⁻¹' L

def openWindow (L : Set N) (j : J) : Set E :=
  ball 0 (C.inner j) ∩ C.model j ⁻¹' interior L

def sourceWindow (L : Set N) (i : ℕ) : Set (M i) :=
  ⋃ j, C.chart j i '' C.openWindow L j

theorem openWindow_subset {L : Set N} (j : J) : C.openWindow L j ⊆ C.compactWindow L j :=
  inter_subset_inter ball_subset_closedBall (preimage_mono interior_subset)

theorem compactWindow_subset {L : Set N} (j : J) : C.compactWindow L j ⊆ ball 0 (C.middle j) :=
  inter_subset_left.trans (closedBall_subset_ball (C.inner_lt j))

theorem isOpen_openWindow (L : Set N) (j : J) : IsOpen (C.openWindow L j) :=
  ((C.model j).continuousOn.mono
    (C.source_eq j ▸ ball_subset_ball ((C.inner_lt j).trans (C.middle_lt j)).le))
    |>.isOpen_inter_preimage isOpen_ball isOpen_interior

theorem isCompact_compactWindow {L : Set N} (hL : IsCompact L) (j : J) :
    IsCompact (C.compactWindow L j) := by
  let K := closedBall (0 : E) (C.inner j)
  let e : K → N := fun x => C.model j x.val
  have hc : Continuous e := continuousOn_iff_continuous_domRestrict.mp
    ((C.model j).continuousOn.mono
      (C.source_eq j ▸ closedBall_subset_ball ((C.inner_lt j).trans (C.middle_lt j))))
  have hh := (hL.isClosed.preimage hc).isCompact.image continuous_subtype_val
  convert hh using 1
  ext z
  constructor
  · exact fun hz => ⟨⟨z, hz.1⟩, hz.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩

theorem isOpen_sourceWindow (L : Set N) (i : ℕ) : IsOpen (C.sourceWindow L i) := by
  apply isOpen_iUnion
  intro j
  apply (C.chart j i).isOpen_image_of_subset_source (C.isOpen_openWindow L j)
  apply (C.openWindow_subset j).trans
  exact (C.compactWindow_subset j).trans ((ball_subset_ball
    ((C.middle_lt j).le.trans (C.outer_le j))).trans (C.harmonic j i).chart.source_subset)

variable {C} {P : ∀ i, M i → N} {O L : Set N} [Finite J]
variable [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]

theorem IsLocalComparison.eventually_injOn_sourceWindow (h : C.IsLocalComparison P O)
    (ho : IsOpen O) (hL : IsCompact L) (hLO : L ⊆ O) :
    ∀ᶠ i in atTop, InjOn (P i) (C.sourceWindow L i) := by
  have hpair j k := h.eventually_separates_pairs ho j k (C.isCompact_compactWindow hL j)
    (C.isCompact_compactWindow hL k) (C.compactWindow_subset j) (C.compactWindow_subset k)
    (fun x hx => hLO hx.2) (fun x hx => hLO hx.2)
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr (hpair j)] with i hi
  intro a ha b hb hEq
  obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp ha
  obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.mp hb
  exact hi j k z (C.openWindow_subset j hz) w (C.openWindow_subset k hw) hEq

end RegularChartFamily
end DifferentialGeometry.HarmonicRadius
