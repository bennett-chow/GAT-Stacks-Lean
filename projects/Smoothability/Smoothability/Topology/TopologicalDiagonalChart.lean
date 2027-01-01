/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Analysis.Normed.Group.Uniform

/-! # Original topological charts near the diagonal

An actual topological chart gives a base-preserving open partial homeomorphism
near the diagonal by subtracting its two original coordinates. Its source and
target are computed exactly. Near each diagonal point, an actual product of an
open base neighborhood and a uniform positive-radius ball lies in the target.

The target of the initial chart is a varying open fibre neighborhood. This
module does not identify it with a full product with the model, nor assert a
microbundle classification or any Kirby--Siebenmann obstruction theorem.
No smoothness, metric on the manifold, compactness or separation is required.
Reference: Friedl--Nagel--Orson--Powell, *A survey of the foundations of
four-manifold theory in the topological category*, section 6.2, Definition 6.15
and its neighborhood-equivalence discussion (p. 48), and Definition 6.18 (p. 49).
The consulted source is `work/ks-references/GuideTopMfd.pdf`, from
https://www.maths.gla.ac.uk/~mpowell/GuideTopMfd.pdf.

-/

public section
noncomputable section

open Set TopologicalSpace Topology

namespace Smoothability

section AdditiveChart

variable {F M : Type*} [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [TopologicalSpace M]

/-- The original chart, the actual additive shear and the original inverse chart
give an open partial homeomorphism from the original product to base-model pairs. -/
@[expose] def topologicalDiagonalChart (e : OpenPartialHomeomorph M F) :
    OpenPartialHomeomorph (M × M) (M × F) :=
  ((e.prod e).trans (Homeomorph.shearAddRight F).symm.toOpenPartialHomeomorph).trans
    (e.symm.prod (OpenPartialHomeomorph.refl F))

/-- The actual source is precisely the product of the original chart domain with itself. -/
theorem topologicalDiagonalChart_source (e : OpenPartialHomeomorph M F) :
    (topologicalDiagonalChart e).source = e.source ×ˢ e.source := by
  ext p
  change (((p.1 ∈ e.source ∧ p.2 ∈ e.source) ∧ True) ∧
    (e p.1 ∈ e.target ∧ True)) ↔ p.1 ∈ e.source ∧ p.2 ∈ e.source
  constructor
  · intro h
    exact h.1.1
  · intro h
    exact ⟨⟨h, trivial⟩, e.map_source h.1, trivial⟩

/-- The actual target consists of precisely the admissible translated original coordinates. -/
theorem topologicalDiagonalChart_target (e : OpenPartialHomeomorph M F) :
    (topologicalDiagonalChart e).target =
      {p : M × F | p.1 ∈ e.source ∧ e p.1 + p.2 ∈ e.target} := by
  ext p
  change ((p.1 ∈ e.source ∧ True) ∧
    (True ∧ e p.1 ∈ e.target ∧ e p.1 + p.2 ∈ e.target)) ↔
      p.1 ∈ e.source ∧ e p.1 + p.2 ∈ e.target
  constructor
  · intro h
    exact ⟨h.1.1, h.2.2.2⟩
  · intro h
    exact ⟨⟨h.1, trivial⟩, trivial, e.map_source h.1, h.2⟩

/-- On its original first-coordinate chart domain, the map subtracts the two
actual chart coordinates and retains the original base point. -/
theorem topologicalDiagonalChart_apply (e : OpenPartialHomeomorph M F)
    (x y : M) (hx : x ∈ e.source) :
    topologicalDiagonalChart e (x, y) = (x, e y - e x) := by
  change (e.symm (e x), -e x + e y) = (x, e y - e x)
  rw [e.left_inv hx, sub_eq_add_neg, add_comm]

/-- The inverse retains the original base point and uses the actual inverse
chart on the sum of the base coordinate and the model displacement. -/
theorem topologicalDiagonalChart_symm_apply (e : OpenPartialHomeomorph M F)
    (x : M) (v : F) (hx : x ∈ e.source) :
    (topologicalDiagonalChart e).symm (x, v) = (x, e.symm (e x + v)) := by
  change (e.symm (e x), e.symm (e x + v)) = (x, e.symm (e x + v))
  rw [e.left_inv hx]

/-- The chart respects the original first projection on its entire actual source. -/
theorem topologicalDiagonalChart_fst (e : OpenPartialHomeomorph M F)
    (p : M × M) (hp : p ∈ (topologicalDiagonalChart e).source) :
    (topologicalDiagonalChart e p).1 = p.1 := by
  rw [topologicalDiagonalChart_source] at hp
  exact congrArg Prod.fst (topologicalDiagonalChart_apply e p.1 p.2 hp.1)

/-- The inverse respects the original first projection on its entire actual target. -/
theorem topologicalDiagonalChart_symm_fst (e : OpenPartialHomeomorph M F)
    (p : M × F) (hp : p ∈ (topologicalDiagonalChart e).target) :
    ((topologicalDiagonalChart e).symm p).1 = p.1 := by
  rw [topologicalDiagonalChart_target] at hp
  exact congrArg Prod.fst (topologicalDiagonalChart_symm_apply e p.1 p.2 hp.1)

/-- Every original diagonal point in the chart lies in its actual source. -/
theorem diagonal_mem_topologicalDiagonalChart_source (e : OpenPartialHomeomorph M F)
    (x : M) (hx : x ∈ e.source) : (x, x) ∈ (topologicalDiagonalChart e).source := by
  rw [topologicalDiagonalChart_source]
  exact ⟨hx, hx⟩

/-- The original diagonal is carried to the actual zero section. -/
theorem topologicalDiagonalChart_diagonal (e : OpenPartialHomeomorph M F)
    (x : M) (hx : x ∈ e.source) : topologicalDiagonalChart e (x, x) = (x, 0) := by
  rw [topologicalDiagonalChart_apply e x x hx, sub_self]

/-- Every zero vector over the original chart domain lies in the actual target. -/
theorem zero_mem_topologicalDiagonalChart_target (e : OpenPartialHomeomorph M F)
    (x : M) (hx : x ∈ e.source) : (x, (0 : F)) ∈ (topologicalDiagonalChart e).target := by
  rw [topologicalDiagonalChart_target]
  exact ⟨hx, by simpa only [add_zero] using e.map_source hx⟩

/-- The inverse sends the actual zero section back to the original diagonal. -/
theorem topologicalDiagonalChart_symm_zero (e : OpenPartialHomeomorph M F)
    (x : M) (hx : x ∈ e.source) : (topologicalDiagonalChart e).symm (x, 0) = (x, x) := by
  rw [topologicalDiagonalChart_symm_apply e x 0 hx, add_zero, e.left_inv hx]

/-- On the actual source, a zero displacement is exactly equality of the two original points. -/
theorem topologicalDiagonalChart_snd_eq_zero_iff (e : OpenPartialHomeomorph M F)
    (p : M × M) (hp : p ∈ (topologicalDiagonalChart e).source) :
    (topologicalDiagonalChart e p).2 = 0 ↔ p.1 = p.2 := by
  rw [topologicalDiagonalChart_source] at hp
  rw [topologicalDiagonalChart_apply e p.1 p.2 hp.1]
  change e p.2 - e p.1 = 0 ↔ p.1 = p.2
  rw [sub_eq_zero]
  constructor
  · intro h
    exact (e.injOn hp.2 hp.1 h).symm
  · intro h
    exact congrArg e h.symm

section ChartedSpace

variable [ChartedSpace F M]

/-- The original chart at a base point produces a topological diagonal chart there. -/
@[expose] def topologicalDiagonalChartAt (x : M) :
    OpenPartialHomeomorph (M × M) (M × F) :=
  topologicalDiagonalChart (chartAt F x)

/-- The chosen topological diagonal chart is defined at its original diagonal point. -/
theorem mem_topologicalDiagonalChartAt_source (x : M) :
    (x, x) ∈ (topologicalDiagonalChartAt (F := F) x).source :=
  diagonal_mem_topologicalDiagonalChart_source (chartAt F x) x (mem_chart_source F x)

/-- The charted-space construction sends its original diagonal point to its zero vector. -/
theorem topologicalDiagonalChartAt_diagonal (x : M) :
    topologicalDiagonalChartAt (F := F) x (x, x) = (x, 0) :=
  topologicalDiagonalChart_diagonal (chartAt F x) x (mem_chart_source F x)

end ChartedSpace
end AdditiveChart

section NormedModel

variable {F M : Type*} [NormedAddCommGroup F] [TopologicalSpace M]

/-- Near each original diagonal point, a genuine open base neighborhood times
a uniform positive-radius model ball lies in the actual diagonal-chart target.
This is a product neighborhood, not an assertion that the entire target is a product. -/
theorem exists_topologicalDiagonalChart_product_neighborhood
    (e : OpenPartialHomeomorph M F) (x : M) (hx : x ∈ e.source) :
    ∃ (U : Opens M) (r : ℝ), x ∈ U ∧ 0 < r ∧ (U : Set M) ⊆ e.source ∧
      (U : Set M) ×ˢ Metric.ball (0 : F) r ⊆ (topologicalDiagonalChart e).target := by
  have hzero := zero_mem_topologicalDiagonalChart_target e x hx
  obtain ⟨u, v, hu, hv, hxu, hzeroV, huv⟩ :=
    isOpen_prod_iff.mp (topologicalDiagonalChart e).open_target x (0 : F) hzero
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds hzeroV)
  refine ⟨⟨u, hu⟩, r, hxu, hr, ?_, ?_⟩
  · intro y hy
    have ht := huv (show (y, (0 : F)) ∈ u ×ˢ v from ⟨hy, hzeroV⟩)
    rw [topologicalDiagonalChart_target] at ht
    exact ht.1
  · intro p hp
    exact huv ⟨hp.1, hball hp.2⟩

/-- An actual charted normed-model space has such a product neighborhood at
every original diagonal point, with no smoothness or nonempty-space hypothesis. -/
theorem exists_topologicalDiagonalChartAt_product_neighborhood [ChartedSpace F M] (x : M) :
    ∃ (U : Opens M) (r : ℝ), x ∈ U ∧ 0 < r ∧
      (U : Set M) ⊆ (chartAt F x).source ∧
      (U : Set M) ×ˢ Metric.ball (0 : F) r ⊆
        (topologicalDiagonalChartAt (F := F) x).target :=
  exists_topologicalDiagonalChart_product_neighborhood
    (chartAt F x) x (mem_chart_source F x)

end NormedModel
end Smoothability
