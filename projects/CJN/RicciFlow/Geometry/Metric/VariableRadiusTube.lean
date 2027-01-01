/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Tubes formed by closed balls with a variable radius. Compactness of the
center set and continuity of the radius imply that the tube is closed. -/

open Set
open scoped NNReal

namespace Metric
variable {X : Type*} [MetricSpace X] (C : Set X) (r : C → ℝ≥0)

/-- The union of the prescribed closed balls. This is CJN Definition 2.3.
Closedness of the union is a theorem under additional hypotheses. -/
def variableRadiusTube : Set X := ⋃ x : C, closedBall (x : X) (r x)

@[simp] theorem mem_variableRadiusTube {y : X} :
    y ∈ variableRadiusTube C r ↔ ∃ x : C, dist y (x : X) ≤ r x := by
  simp only [variableRadiusTube, mem_iUnion, mem_closedBall]

theorem subset_variableRadiusTube : C ⊆ variableRadiusTube C r := by
  intro x hx
  exact (mem_variableRadiusTube C r).mpr ⟨⟨x, hx⟩, by simp⟩

@[simp] theorem variableRadiusTube_zero : variableRadiusTube C (fun _ => 0) = C := by
  ext x
  simp [mem_variableRadiusTube]

theorem isClosed_variableRadiusTube (hC : IsCompact C) (hr : Continuous r) :
    IsClosed (variableRadiusTube C r) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let s : Set (C × X) := {z | dist z.2 (z.1 : X) ≤ r z.1}
  have hs : IsClosed s := isClosed_le
    (continuous_snd.dist (continuous_subtype_val.comp continuous_fst))
    (NNReal.continuous_coe.comp (hr.comp continuous_fst))
  have he : Prod.snd '' s = variableRadiusTube C r := by
    ext y
    simp only [mem_image, mem_variableRadiusTube]
    constructor
    · rintro ⟨⟨x, z⟩, hx, rfl⟩
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨(x, y), hx, rfl⟩
  rw [← he]
  exact isClosedMap_snd_of_compactSpace s hs

theorem isOpen_ball_sdiff_variableRadiusTube (hC : IsCompact C) (hr : Continuous r)
    (p : X) (R : ℝ) : IsOpen (ball p R \ variableRadiusTube C r) :=
  isOpen_ball.sdiff (isClosed_variableRadiusTube C r hC hr)

end Metric
