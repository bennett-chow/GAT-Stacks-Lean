/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopologicalDiagonalChart
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.ContinuousMap.Basic

/-! # Microbundle neighborhoods for the original topological diagonal

The section and projection are fixed continuous maps on the original spaces.
A local microbundle chart has an actual open source and target exactly the
product of an open base set with the full model. It exposes a homeomorphism
between that source and the product with the base subtype.

For the original diagonal and first projection, the varying target of a
topological diagonal chart is first restricted to a uniform product with a
positive-radius ball. The zero-preserving ball homeomorphism then gives the
full model fibre. No stable equivalence, classification or obstruction class
is introduced here.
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

section Microbundle

variable (F : Type*) [TopologicalSpace F] [Zero F]
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]

/-- A genuine local microbundle chart for fixed original section and projection
maps. Its full-model target is an equality of actual subsets, not a hypothesis
of variable-radius local triviality. -/
structure TopologicalMicrobundleChart (i : C(B, X)) (p : C(X, B)) where
  /-- The actual open base neighborhood. -/
  baseSet : Opens B
  /-- An actual open partial homeomorphism on the original total space. -/
  chart : OpenPartialHomeomorph X (B × F)
  /-- The target contains every model vector over precisely the base neighborhood. -/
  target_eq : chart.target = (baseSet : Set B) ×ˢ (univ : Set F)
  /-- Every section point over the base neighborhood lies in the chart source. -/
  section_mem_source : ∀ b ∈ baseSet, i b ∈ chart.source
  /-- The original section becomes the zero section. -/
  chart_section : ∀ b ∈ baseSet, chart (i b) = (b, 0)
  /-- The first coordinate is the original projection throughout the source. -/
  chart_fst : ∀ z ∈ chart.source, (chart z).1 = p z

namespace TopologicalMicrobundleChart

variable {F} {i : C(B, X)} {p : C(X, B)} (c : TopologicalMicrobundleChart F i p)

/-- The actual open neighborhood of the section in the original total space. -/
@[expose] def totalSet : Opens X := ⟨c.chart.source, c.chart.open_source⟩

/-- The chart gives a genuine homeomorphism to the full product with the base subtype. -/
@[expose] def homeomorph : c.totalSet ≃ₜ c.baseSet × F :=
  (((c.chart.toHomeomorphSourceTarget).trans (Homeomorph.setCongr c.target_eq)).trans
    (Homeomorph.Set.prod (c.baseSet : Set B) (univ : Set F))).trans
      ((Homeomorph.refl c.baseSet).prodCongr (Homeomorph.Set.univ F))

/-- The homeomorphism uses exactly the coordinates of the actual open partial homeomorphism. -/
theorem homeomorph_coordinates (z : c.totalSet) :
    ((c.homeomorph z).1.val, (c.homeomorph z).2) = c.chart z.val := by
  rfl

/-- The actual homeomorphism preserves the original projection. -/
theorem homeomorph_fst (z : c.totalSet) :
    (c.homeomorph z).1.val = p z.val := by
  exact (congrArg Prod.fst (c.homeomorph_coordinates z)).trans
    (c.chart_fst z.val z.property)

/-- Every point of the total neighborhood projects into the actual base neighborhood. -/
theorem projection_mem_baseSet (z : c.totalSet) : p z.val ∈ c.baseSet := by
  rw [← c.homeomorph_fst z]
  exact (c.homeomorph z).1.property

/-- The genuine homeomorphism carries the original section to zero in the full model. -/
theorem homeomorph_section (b : c.baseSet) :
    c.homeomorph ⟨i b.val, c.section_mem_source b.val b.property⟩ = (b, 0) := by
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst
      ((c.homeomorph_coordinates ⟨i b.val, c.section_mem_source b.val b.property⟩).trans
        (c.chart_section b.val b.property))
  · exact congrArg (fun z : B × F => z.2)
      ((c.homeomorph_coordinates ⟨i b.val, c.section_mem_source b.val b.property⟩).trans
        (c.chart_section b.val b.property))

/-- The inverse homeomorphism also preserves the original projection. -/
theorem projection_homeomorph_symm (b : c.baseSet) (v : F) :
    p (c.homeomorph.symm (b, v)).val = b.val := by
  have h := c.homeomorph_fst (c.homeomorph.symm (b, v))
  rw [c.homeomorph.apply_symm_apply] at h
  exact h.symm

/-- Zero in the full-model product is sent back to the original section. -/
theorem homeomorph_symm_zero (b : c.baseSet) :
    (c.homeomorph.symm (b, 0)).val = i b.val := by
  have h := congrArg c.homeomorph.symm (c.homeomorph_section b)
  rw [c.homeomorph.symm_apply_apply] at h
  exact (congrArg Subtype.val h).symm

end TopologicalMicrobundleChart

/-- The local microbundle condition on fixed original continuous section and
projection maps. This records genuine neighborhoods with the full model fibre. -/
structure IsTopologicalMicrobundle (i : C(B, X)) (p : C(X, B)) : Prop where
  /-- The original projection is a left inverse of the original section. -/
  projection_section : ∀ b, p (i b) = b
  /-- Each section point has an actual full-model microbundle chart. -/
  locally_trivial : ∀ b, ∃ c : TopologicalMicrobundleChart F i p, b ∈ c.baseSet

end Microbundle

section Diagonal

variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]

/-- The original diagonal, as a continuous map with the original product topology. -/
@[expose] def topologicalDiagonalSection : C(M, M × M) :=
  (ContinuousMap.id M).prodMk (ContinuousMap.id M)

/-- The original first projection, as a continuous map with the original product topology. -/
@[expose] def topologicalDiagonalProjection : C(M × M, M) := ContinuousMap.fst

/-- Restrict the original diagonal coordinates to a uniform product with a ball,
then expand the ball to the full real normed model using its actual homeomorphism. -/
@[expose] def diagonalMicrobundleCoordinates (e : OpenPartialHomeomorph M F)
    (U : Opens M) (r : ℝ) : OpenPartialHomeomorph (M × M) (M × F) :=
  (topologicalDiagonalChart e).trans
    ((OpenPartialHomeomorph.ofSet (U : Set M) U.isOpen).prod
      (OpenPartialHomeomorph.univBall (0 : F) r).symm)

/-- The actual source is the original source restricted to the preimage of the
uniform base-by-ball product. -/
theorem diagonalMicrobundleCoordinates_source (e : OpenPartialHomeomorph M F)
    (U : Opens M) (r : ℝ) (hr : 0 < r) :
    (diagonalMicrobundleCoordinates e U r).source =
      (topologicalDiagonalChart e).source ∩
        (topologicalDiagonalChart e) ⁻¹' ((U : Set M) ×ˢ Metric.ball (0 : F) r) := by
  change (topologicalDiagonalChart e).source ∩
      (topologicalDiagonalChart e) ⁻¹'
        ((U : Set M) ×ˢ (OpenPartialHomeomorph.univBall (0 : F) r).target) = _
  rw [OpenPartialHomeomorph.univBall_target (0 : F) hr]

/-- Uniform product containment makes the target exactly the full product. -/
theorem diagonalMicrobundleCoordinates_target (e : OpenPartialHomeomorph M F)
    (U : Opens M) (r : ℝ) (hr : 0 < r)
    (hball : (U : Set M) ×ˢ Metric.ball (0 : F) r ⊆
      (topologicalDiagonalChart e).target) :
    (diagonalMicrobundleCoordinates e U r).target = (U : Set M) ×ˢ (univ : Set F) := by
  ext z
  change ((z.1 ∈ U ∧ z.2 ∈ (OpenPartialHomeomorph.univBall (0 : F) r).source) ∧
    (z.1, OpenPartialHomeomorph.univBall (0 : F) r z.2) ∈
      (topologicalDiagonalChart e).target) ↔ z.1 ∈ U ∧ z.2 ∈ (univ : Set F)
  rw [OpenPartialHomeomorph.univBall_source]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, hball ⟨h.1, ?_⟩⟩
    have ht := (OpenPartialHomeomorph.univBall (0 : F) r).map_source
      (show z.2 ∈ (OpenPartialHomeomorph.univBall (0 : F) r).source by
        rw [OpenPartialHomeomorph.univBall_source]
        trivial)
    rwa [OpenPartialHomeomorph.univBall_target (0 : F) hr] at ht

/-- The full-model coordinates use the actual zero-preserving inverse ball map. -/
theorem diagonalMicrobundleCoordinates_apply (e : OpenPartialHomeomorph M F)
    (U : Opens M) (r : ℝ) (x y : M) (hx : x ∈ e.source) :
    diagonalMicrobundleCoordinates e U r (x, y) =
      (x, (OpenPartialHomeomorph.univBall (0 : F) r).symm (e y - e x)) := by
  change ((topologicalDiagonalChart e (x, y)).1,
    (OpenPartialHomeomorph.univBall (0 : F) r).symm
      (topologicalDiagonalChart e (x, y)).2) = _
  rw [topologicalDiagonalChart_apply e x y hx]

/-- The inverse uses the actual ball map and the original inverse topological chart. -/
theorem diagonalMicrobundleCoordinates_symm_apply (e : OpenPartialHomeomorph M F)
    (U : Opens M) (r : ℝ) (x : M) (v : F) (hx : x ∈ e.source) :
    (diagonalMicrobundleCoordinates e U r).symm (x, v) =
      (x, e.symm (e x + OpenPartialHomeomorph.univBall (0 : F) r v)) := by
  change (topologicalDiagonalChart e).symm
    (x, OpenPartialHomeomorph.univBall (0 : F) r v) = _
  exact topologicalDiagonalChart_symm_apply e x _ hx

/-- The actual diagonal lies in the genuinely shrunk source over the chosen base set. -/
theorem diagonal_mem_diagonalMicrobundleCoordinates_source
    (e : OpenPartialHomeomorph M F) (U : Opens M) (r : ℝ) (hr : 0 < r)
    (hU : (U : Set M) ⊆ e.source) (x : M) (hx : x ∈ U) :
    (x, x) ∈ (diagonalMicrobundleCoordinates e U r).source := by
  rw [diagonalMicrobundleCoordinates_source e U r hr]
  refine ⟨diagonal_mem_topologicalDiagonalChart_source e x (hU hx), ?_⟩
  change topologicalDiagonalChart e (x, x) ∈ (U : Set M) ×ˢ Metric.ball (0 : F) r
  rw [topologicalDiagonalChart_diagonal e x (hU hx)]
  exact ⟨hx, Metric.mem_ball_self hr⟩

/-- The diagonal is zero even after expansion to the full model fibre. -/
theorem diagonalMicrobundleCoordinates_diagonal (e : OpenPartialHomeomorph M F)
    (U : Opens M) (r : ℝ) (x : M) (hx : x ∈ e.source) :
    diagonalMicrobundleCoordinates e U r (x, x) = (x, 0) := by
  rw [diagonalMicrobundleCoordinates_apply e U r x x hx, sub_self,
    OpenPartialHomeomorph.univBall_symm_apply_center]

/-- The first projection remains the original first projection on the shrunk source. -/
theorem diagonalMicrobundleCoordinates_fst (e : OpenPartialHomeomorph M F)
    (U : Opens M) (r : ℝ) (hr : 0 < r)
    (z : M × M) (hz : z ∈ (diagonalMicrobundleCoordinates e U r).source) :
    (diagonalMicrobundleCoordinates e U r z).1 = z.1 := by
  rw [diagonalMicrobundleCoordinates_source e U r hr] at hz
  change (topologicalDiagonalChart e z).1 = z.1
  exact topologicalDiagonalChart_fst e z hz.1

/-- Uniform product shrinking and the actual ball homeomorphism give a genuine
full-model microbundle chart for the original diagonal and first projection. -/
@[expose] def topologicalDiagonalMicrobundleChart (e : OpenPartialHomeomorph M F)
    (U : Opens M) (r : ℝ) (hr : 0 < r) (hU : (U : Set M) ⊆ e.source)
    (hball : (U : Set M) ×ˢ Metric.ball (0 : F) r ⊆
      (topologicalDiagonalChart e).target) :
    TopologicalMicrobundleChart F
      (topologicalDiagonalSection (M := M)) (topologicalDiagonalProjection (M := M)) where
  baseSet := U
  chart := diagonalMicrobundleCoordinates e U r
  target_eq := diagonalMicrobundleCoordinates_target e U r hr hball
  section_mem_source := diagonal_mem_diagonalMicrobundleCoordinates_source e U r hr hU
  chart_section := fun x hx => diagonalMicrobundleCoordinates_diagonal e U r x (hU hx)
  chart_fst := diagonalMicrobundleCoordinates_fst e U r hr

/-- Every original topological chart domain point has a genuine diagonal microbundle chart. -/
theorem exists_topologicalDiagonalMicrobundleChart (e : OpenPartialHomeomorph M F)
    (x : M) (hx : x ∈ e.source) :
    ∃ c : TopologicalMicrobundleChart F
      (topologicalDiagonalSection (M := M)) (topologicalDiagonalProjection (M := M)),
      x ∈ c.baseSet := by
  obtain ⟨U, r, hxU, hr, hU, hball⟩ :=
    exists_topologicalDiagonalChart_product_neighborhood e x hx
  exact ⟨topologicalDiagonalMicrobundleChart e U r hr hU hball, hxU⟩

/-- The original diagonal and first projection form a microbundle on any actual
space charted over a real normed model. No finite dimension, positive rank,
nonempty base, completeness, smoothness or separation assumption is needed. -/
theorem isTopologicalMicrobundle_diagonal [ChartedSpace F M] :
    IsTopologicalMicrobundle F
      (topologicalDiagonalSection (M := M)) (topologicalDiagonalProjection (M := M)) where
  projection_section := fun _ => rfl
  locally_trivial := fun x => exists_topologicalDiagonalMicrobundleChart
    (chartAt F x) x (mem_chart_source F x)

end Diagonal
end Smoothability
