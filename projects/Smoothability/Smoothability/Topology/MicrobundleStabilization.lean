/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ProductMicrobundle
public import Mathlib.Topology.Constructions.SumProd

/-! # Stabilization on the original total space

A microbundle on fixed maps `i : B → X` and `p : X → B` stabilizes by a
pointed topological model `V` on the actual product `X × V`. The new section
is `(i b, 0)` and the projection is `p ∘ Prod.fst`. Each actual original chart
is multiplied by the identity of `V`, then reassociated. Its source is exactly
the original source times all of `V`; its target is the full product of the
unchanged base neighborhood with the model `F × V`.

No compactness, separation, metric, linear structure, dimension or nonempty
base assumption is required. This is the stabilization construction itself,
not a stable classification or an obstruction theorem.
-/

public section

open Set TopologicalSpace

namespace Smoothability

namespace MicrobundleStabilization

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  (V : Type*) [TopologicalSpace V]

/-- Stabilization retains the original projection on the first total-space factor. -/
@[expose] def projectionMap (p : C(X, B)) : C(X × V, B) :=
  p.comp ContinuousMap.fst

/-- The stabilized projection is literally the original projection of the first coordinate. -/
theorem projectionMap_apply (p : C(X, B)) (z : X × V) :
    projectionMap V p z = p z.1 := rfl

variable [Zero V]

/-- The stabilized section uses the original section and the distinguished model point. -/
@[expose] def sectionMap (i : C(B, X)) : C(B, X × V) :=
  i.prodMk (ContinuousMap.const B (0 : V))

/-- The stabilized section has its actual original product coordinates. -/
theorem sectionMap_apply (i : C(B, X)) (b : B) :
    sectionMap V i b = (i b, 0) := rfl

/-- The section/projection composite is unchanged by stabilization. -/
theorem projectionMap_sectionMap (i : C(B, X)) (p : C(X, B)) (b : B) :
    projectionMap V p (sectionMap V i b) = p (i b) := rfl

end MicrobundleStabilization

namespace TopologicalMicrobundleChart

variable {B X F : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace F] [Zero F] {i : C(B, X)} {p : C(X, B)}
  (c : TopologicalMicrobundleChart F i p) (V : Type*) [TopologicalSpace V]

/-- The original chart times the actual identity, followed by product reassociation. -/
@[expose] def stabilizationCoordinates :
    OpenPartialHomeomorph (X × V) (B × (F × V)) :=
  (c.chart.prod (OpenPartialHomeomorph.refl V)).trans
    (Homeomorph.prodAssoc B F V).toOpenPartialHomeomorph

/-- Stabilization retains precisely the original chart source,
with unrestricted added coordinate. -/
theorem stabilizationCoordinates_source :
    (c.stabilizationCoordinates V).source = c.chart.source ×ˢ (univ : Set V) := by
  ext z
  change ((z.1 ∈ c.chart.source ∧ True) ∧ True) ↔ z.1 ∈ c.chart.source ∧ True
  simp only [and_true]

/-- The stabilized target has the full new model over the unchanged original base neighborhood. -/
theorem stabilizationCoordinates_target :
    (c.stabilizationCoordinates V).target = (c.baseSet : Set B) ×ˢ (univ : Set (F × V)) := by
  ext z
  change (True ∧ ((z.1, z.2.1) ∈ c.chart.target ∧ True)) ↔ z.1 ∈ c.baseSet ∧ True
  rw [c.target_eq]
  simp only [mem_prod, mem_univ, and_true, true_and]
  rfl

/-- The totalized forward map retains both original chart coordinates and the added vector. -/
theorem stabilizationCoordinates_apply (z : X × V) :
    c.stabilizationCoordinates V z = ((c.chart z.1).1, ((c.chart z.1).2, z.2)) := rfl

/-- The totalized inverse uses exactly the original inverse chart and the added coordinate. -/
theorem stabilizationCoordinates_symm_apply (z : B × (F × V)) :
    (c.stabilizationCoordinates V).symm z = (c.chart.symm (z.1, z.2.1), z.2.2) := rfl

variable [Zero V]

/-- Stabilize an actual microbundle chart on the original product total space. -/
@[expose] def stabilize :
    TopologicalMicrobundleChart (F × V)
      (MicrobundleStabilization.sectionMap V i) (MicrobundleStabilization.projectionMap V p) where
  baseSet := c.baseSet
  chart := c.stabilizationCoordinates V
  target_eq := c.stabilizationCoordinates_target V
  section_mem_source := by
    intro b hb
    rw [c.stabilizationCoordinates_source V]
    exact ⟨c.section_mem_source b hb, mem_univ _⟩
  chart_section := by
    intro b hb
    change ((c.chart (i b)).1, ((c.chart (i b)).2, (0 : V))) = (b, (0, 0))
    rw [c.chart_section b hb]
  chart_fst := by
    intro z hz
    rw [c.stabilizationCoordinates_source V] at hz
    exact c.chart_fst z.1 hz.1

/-- The stabilized chart uses the same original base open set. -/
theorem stabilize_baseSet : (c.stabilize V).baseSet = c.baseSet := rfl

/-- Its actual chart is the original chart product followed by reassociation. -/
theorem stabilize_chart : (c.stabilize V).chart = c.stabilizationCoordinates V := rfl

/-- No points are added to or removed from the original source factor. -/
theorem stabilize_source :
    (c.stabilize V).chart.source = c.chart.source ×ˢ (univ : Set V) :=
  c.stabilizationCoordinates_source V

/-- Every new model point over the original base neighborhood lies in the actual target. -/
theorem stabilize_target :
    (c.stabilize V).chart.target = (c.baseSet : Set B) ×ˢ (univ : Set (F × V)) :=
  c.stabilizationCoordinates_target V

/-- Exact original coordinates of the stabilized chart, including its totalized values. -/
theorem stabilize_apply (z : X × V) :
    (c.stabilize V).chart z = ((c.chart z.1).1, ((c.chart z.1).2, z.2)) := rfl

/-- Exact original coordinates of the inverse stabilized chart. -/
theorem stabilize_symm_apply (z : B × (F × V)) :
    (c.stabilize V).chart.symm z = (c.chart.symm (z.1, z.2.1), z.2.2) := rfl

/-- On the actual chart source the first coordinate is the original projection. -/
theorem stabilize_apply_of_mem (x : X) (hx : x ∈ c.chart.source) (v : V) :
    (c.stabilize V).chart (x, v) = (p x, ((c.chart x).2, v)) := by
  change ((c.chart x).1, ((c.chart x).2, v)) = (p x, ((c.chart x).2, v))
  rw [c.chart_fst x hx]

/-- Every full-model inverse point stays in the genuine original product source. -/
theorem stabilize_symm_mem_source (b : B) (hb : b ∈ c.baseSet) (w : F) (v : V) :
    (c.stabilize V).chart.symm (b, (w, v)) ∈ c.chart.source ×ˢ (univ : Set V) := by
  have hq : (b, w) ∈ c.chart.target := by
    rw [c.target_eq]
    exact ⟨hb, mem_univ _⟩
  exact ⟨c.chart.map_target hq, mem_univ _⟩

/-- The inverse full-model chart lies over the specified original base point. -/
theorem stabilize_symm_projection (b : B) (hb : b ∈ c.baseSet) (w : F) (v : V) :
    MicrobundleStabilization.projectionMap V p
      ((c.stabilize V).chart.symm (b, (w, v))) = b := by
  have hq : (b, w) ∈ c.chart.target := by
    rw [c.target_eq]
    exact ⟨hb, mem_univ _⟩
  have h := c.chart_fst (c.chart.symm (b, w)) (c.chart.map_target hq)
  rw [c.chart.right_inv hq] at h
  exact h.symm

/-- Zero in the full stabilized model returns the exact stabilized original section. -/
theorem stabilize_symm_zero (b : B) (hb : b ∈ c.baseSet) :
    (c.stabilize V).chart.symm (b, 0) = MicrobundleStabilization.sectionMap V i b := by
  have h := c.chart.left_inv (c.section_mem_source b hb)
  rw [c.chart_section b hb] at h
  change (c.chart.symm (b, 0), (0 : V)) = (i b, 0)
  rw [h]

end TopologicalMicrobundleChart

variable {B X F : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace F] [Zero F] {i : C(B, X)} {p : C(X, B)}

/-- Every original microbundle stabilizes by an arbitrary pointed topological model,
with the original product topology, zero section and projection. -/
theorem IsTopologicalMicrobundle.stabilize (h : IsTopologicalMicrobundle F i p)
    (V : Type*) [TopologicalSpace V] [Zero V] :
    IsTopologicalMicrobundle (F × V)
      (MicrobundleStabilization.sectionMap V i) (MicrobundleStabilization.projectionMap V p) where
  projection_section := fun b => h.projection_section b
  locally_trivial := by
    intro b
    obtain ⟨c, hc⟩ := h.locally_trivial b
    exact ⟨c.stabilize V, hc⟩

end Smoothability
