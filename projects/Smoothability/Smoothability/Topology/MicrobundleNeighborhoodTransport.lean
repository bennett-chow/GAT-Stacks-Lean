/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.MicrobundleNeighborhoodEquiv

/-! # Microbundle charts inside prescribed section neighborhoods

A full-model microbundle chart can be refined near a section point inside any
specified open total-space neighborhood. The proof extracts a uniform product
of an open base set and a positive-radius model ball inside the original chart
target and the inverse image of the prescribed neighborhood. Expanding that ball
gives a full-model target again.

This refinement supplies the actual source containment needed to transport local
charts across a section-neighborhood equivalence. An arbitrary restriction of a
chart is never assumed to retain its full-product target.
-/

public section
noncomputable section

open Set TopologicalSpace Topology

namespace Smoothability

section BallRefinement

variable {F B X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [TopologicalSpace X]
  {i : C(B, X)} {p : C(X, B)}

namespace TopologicalMicrobundleChart

variable (c : TopologicalMicrobundleChart F i p)

/-- Restrict the original chart to a smaller base-by-ball product and expand
the ball by its actual zero-preserving homeomorphism to the full model. -/
@[expose] def ballRefinement (U : Opens B) (r : ℝ) (hr : 0 < r)
    (hU : (U : Set B) ⊆ c.baseSet) : TopologicalMicrobundleChart F i p where
  baseSet := U
  chart := c.chart.trans
    ((OpenPartialHomeomorph.ofSet (U : Set B) U.isOpen).prod
      (OpenPartialHomeomorph.univBall (0 : F) r).symm)
  target_eq := by
    ext z
    change ((z.1 ∈ U ∧ z.2 ∈ (OpenPartialHomeomorph.univBall (0 : F) r).source) ∧
      (z.1, OpenPartialHomeomorph.univBall (0 : F) r z.2) ∈ c.chart.target) ↔
        z.1 ∈ U ∧ z.2 ∈ (univ : Set F)
    rw [OpenPartialHomeomorph.univBall_source]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rw [c.target_eq]
      exact ⟨hU h.1, trivial⟩
  section_mem_source := by
    intro b hb
    change i b ∈ c.chart.source ∧
      c.chart (i b) ∈ (U : Set B) ×ˢ (OpenPartialHomeomorph.univBall (0 : F) r).target
    refine ⟨c.section_mem_source b (hU hb), ?_⟩
    rw [c.chart_section b (hU hb), OpenPartialHomeomorph.univBall_target (0 : F) hr]
    exact ⟨hb, Metric.mem_ball_self hr⟩
  chart_section := by
    intro b hb
    change ((c.chart (i b)).1,
      (OpenPartialHomeomorph.univBall (0 : F) r).symm (c.chart (i b)).2) = (b, 0)
    rw [c.chart_section b (hU hb)]
    exact congrArg (fun v : F => (b, v))
      (OpenPartialHomeomorph.univBall_symm_apply_center (0 : F) r)
  chart_fst := by
    intro x hx
    change x ∈ c.chart.source ∧
      c.chart x ∈ (U : Set B) ×ˢ (OpenPartialHomeomorph.univBall (0 : F) r).target at hx
    change (c.chart x).1 = p x
    exact c.chart_fst x hx.1

/-- The refined base is precisely the chosen open base neighborhood. -/
theorem ballRefinement_baseSet (U : Opens B) (r : ℝ) (hr : 0 < r)
    (hU : (U : Set B) ⊆ c.baseSet) : (c.ballRefinement U r hr hU).baseSet = U := rfl

/-- The actual refined source is the inverse image of the uniform base-by-ball
product, intersected with the original chart source. -/
theorem ballRefinement_source (U : Opens B) (r : ℝ) (hr : 0 < r)
    (hU : (U : Set B) ⊆ c.baseSet) :
    (c.ballRefinement U r hr hU).chart.source = c.chart.source ∩
      c.chart ⁻¹' ((U : Set B) ×ˢ Metric.ball (0 : F) r) := by
  change c.chart.source ∩ c.chart ⁻¹'
    ((U : Set B) ×ˢ (OpenPartialHomeomorph.univBall (0 : F) r).target) = _
  rw [OpenPartialHomeomorph.univBall_target (0 : F) hr]

/-- Refinement preserves the original first coordinate and expands only its actual fibre value. -/
theorem ballRefinement_apply (U : Opens B) (r : ℝ) (hr : 0 < r)
    (hU : (U : Set B) ⊆ c.baseSet) (x : X) :
    (c.ballRefinement U r hr hU).chart x =
      ((c.chart x).1, (OpenPartialHomeomorph.univBall (0 : F) r).symm (c.chart x).2) := rfl

/-- The inverse uses the original inverse chart after the actual ball homeomorphism. -/
theorem ballRefinement_symm_apply (U : Opens B) (r : ℝ) (hr : 0 < r)
    (hU : (U : Set B) ⊆ c.baseSet) (b : B) (v : F) :
    (c.ballRefinement U r hr hU).chart.symm (b, v) =
      c.chart.symm (b, OpenPartialHomeomorph.univBall (0 : F) r v) := rfl

/-- Near a specified section point, an actual uniform ball refinement has source
inside any prescribed open neighborhood of that point in the original total space. -/
theorem exists_ballRefinement_source_subset (b : B) (hb : b ∈ c.baseSet)
    (W : Opens X) (hW : i b ∈ W) :
    ∃ (U : Opens B) (r : ℝ) (hr : 0 < r) (hU : (U : Set B) ⊆ c.baseSet),
      b ∈ U ∧ (c.ballRefinement U r hr hU).chart.source ⊆ c.chart.source ∩ (W : Set X) := by
  let S : Set (B × F) := c.chart.target ∩ c.chart.symm ⁻¹' (W : Set X)
  have hS : IsOpen S := c.chart.isOpen_inter_preimage_symm W.isOpen
  have hz : (b, (0 : F)) ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [c.target_eq]
      exact ⟨hb, trivial⟩
    · change c.chart.symm (b, (0 : F)) ∈ W
      rw [← c.chart_section b hb, c.chart.left_inv (c.section_mem_source b hb)]
      exact hW
  obtain ⟨u, v, hu, hv, hbu, hzv, huv⟩ := isOpen_prod_iff.mp hS b (0 : F) hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds hzv)
  let U : Opens B := ⟨u, hu⟩
  have hU : (U : Set B) ⊆ c.baseSet := by
    intro y hy
    have ht := (huv (show (y, (0 : F)) ∈ u ×ˢ v from ⟨hy, hzv⟩)).1
    rw [c.target_eq] at ht
    exact ht.1
  have hUS : (U : Set B) ×ˢ Metric.ball (0 : F) r ⊆ S := by
    intro z hz'
    exact huv ⟨hz'.1, hball hz'.2⟩
  refine ⟨U, r, hr, hU, hbu, ?_⟩
  intro x hx
  rw [c.ballRefinement_source U r hr hU] at hx
  refine ⟨hx.1, ?_⟩
  have h := (hUS hx.2).2
  change c.chart.symm (c.chart x) ∈ W at h
  rwa [c.chart.left_inv hx.1] at h

/-- A full-model microbundle chart can be genuinely refined inside any open
total-space neighborhood of one of its section points. -/
theorem exists_refinement_source_subset (b : B) (hb : b ∈ c.baseSet)
    (W : Opens X) (hW : i b ∈ W) :
    ∃ d : TopologicalMicrobundleChart F i p, b ∈ d.baseSet ∧
      (d.baseSet : Set B) ⊆ c.baseSet ∧ d.chart.source ⊆ c.chart.source ∩ (W : Set X) := by
  obtain ⟨U, r, hr, hU, hbU, hsource⟩ := c.exists_ballRefinement_source_subset b hb W hW
  exact ⟨c.ballRefinement U r hr hU, hbU, hU, hsource⟩

end TopologicalMicrobundleChart
end BallRefinement

section SourceContainedTransport

variable {F B X Y : Type*} [TopologicalSpace F] [Zero F]
  [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  {iX : C(B, X)} {pX : C(X, B)} {iY : C(B, Y)} {pY : C(Y, B)}

namespace TopologicalMicrobundleChart

variable (c : TopologicalMicrobundleChart F iX pX)
  (e : SectionNeighborhoodEquiv iX pX iY pY)

/-- Transport an actual local chart after its full source has been placed inside
the equivalence source. This containment proves that the entire full-model target survives. -/
@[expose] def transportOfSourceSubset (hc : c.chart.source ⊆ e.chart.source) :
    TopologicalMicrobundleChart F iY pY where
  baseSet := c.baseSet
  chart := e.chart.symm.trans c.chart
  target_eq := by
    calc
      (e.chart.symm.trans c.chart).target = c.chart.target := by
        ext z
        change (z ∈ c.chart.target ∧ c.chart.symm z ∈ e.chart.source) ↔
          z ∈ c.chart.target
        exact ⟨And.left, fun hz => ⟨hz, hc (c.chart.map_target hz)⟩⟩
      _ = (c.baseSet : Set B) ×ˢ (univ : Set F) := c.target_eq
  section_mem_source := by
    intro b hb
    change iY b ∈ e.chart.target ∧ e.chart.symm (iY b) ∈ c.chart.source
    refine ⟨e.target_section b, ?_⟩
    rw [e.symm_map_section b]
    exact c.section_mem_source b hb
  chart_section := by
    intro b hb
    change c.chart (e.chart.symm (iY b)) = (b, 0)
    rw [e.symm_map_section b]
    exact c.chart_section b hb
  chart_fst := by
    intro y hy
    change y ∈ e.chart.target ∧ e.chart.symm y ∈ c.chart.source at hy
    exact (c.chart_fst (e.chart.symm y) hy.2).trans (e.symm_map_projection y hy.1)

/-- Transport retains precisely the refined chart's actual base neighborhood. -/
theorem transportOfSourceSubset_baseSet (hc : c.chart.source ⊆ e.chart.source) :
    (c.transportOfSourceSubset e hc).baseSet = c.baseSet := rfl

/-- The transported chart has exactly the compatible target-side neighborhood as source. -/
theorem transportOfSourceSubset_source (hc : c.chart.source ⊆ e.chart.source) :
    (c.transportOfSourceSubset e hc).chart.source =
      e.chart.target ∩ e.chart.symm ⁻¹' c.chart.source := rfl

/-- Its coordinates are the original refined chart applied after the actual inverse equivalence. -/
theorem transportOfSourceSubset_apply (hc : c.chart.source ⊆ e.chart.source) (y : Y) :
    (c.transportOfSourceSubset e hc).chart y = c.chart (e.chart.symm y) := rfl

/-- The inverse coordinates return through the actual forward neighborhood equivalence. -/
theorem transportOfSourceSubset_symm_apply (hc : c.chart.source ⊆ e.chart.source) (z : B × F) :
    (c.transportOfSourceSubset e hc).chart.symm z = e.chart (c.chart.symm z) := rfl

end TopologicalMicrobundleChart
end SourceContainedTransport

section MicrobundleTransport

variable {F B X Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  {iX : C(B, X)} {pX : C(X, B)} {iY : C(B, Y)} {pY : C(Y, B)}

namespace IsTopologicalMicrobundle

/-- The microbundle property transfers across an actual section-neighborhood
equivalence. Local charts are first refined inside its source by a uniform ball
construction, so the transported targets are proved to contain the full model. -/
theorem transport (h : IsTopologicalMicrobundle F iX pX)
    (e : SectionNeighborhoodEquiv iX pX iY pY) : IsTopologicalMicrobundle F iY pY where
  projection_section := by
    intro b
    have hp := e.map_projection (iX b) (e.source_section b)
    rw [e.map_section b, h.projection_section b] at hp
    exact hp
  locally_trivial := by
    intro b
    obtain ⟨c, hb⟩ := h.locally_trivial b
    obtain ⟨d, hbd, _, hd⟩ :=
      c.exists_refinement_source_subset b hb e.source (e.source_section b)
    let hde : d.chart.source ⊆ e.chart.source := fun _ hx => (hd hx).2
    exact ⟨d.transportOfSourceSubset e hde, hbd⟩

/-- The genuine microbundle condition is preserved by actual section-neighborhood equivalence. -/
theorem iff_of_sectionNeighborhoodEquiv (e : SectionNeighborhoodEquiv iX pX iY pY) :
    IsTopologicalMicrobundle F iX pX ↔ IsTopologicalMicrobundle F iY pY :=
  ⟨fun h => h.transport e, fun h => h.transport e.symm⟩

end IsTopologicalMicrobundle
end MicrobundleTransport
end Smoothability
