/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenEmbeddingImageStability
public import Smoothability.Topology.CompactEmbeddingInverseControl

/-! # Simultaneous compact image and inverse-coordinate control

For nearby original origin-fixing open embeddings, the inner compact image
stays in the perturbed outer image, and actual inverse coordinates are close.
Separate inner and outer radii retain the needed margin; the inverse tolerance
is independent. This combines the two proved ingredients of Kister's compact
control argument, Proposition 1, pp.191--192, in
`work/ks-references/Kister1964Microbundles.pdf`.
-/

public section

open Set Topology Metric

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- One positive uniform tolerance gives both actual common-image inclusion
and inverse-coordinate control on the original closed balls. All claims concern
the original maps; no global inverse or surjectivity is assumed. -/
theorem exists_pos_image_subset_and_inverse_control
    (g : C(E, E)) (hg : IsOpenEmbedding g) (hgzero : g 0 = 0)
    (r R : ℝ) (hr : 0 ≤ r) (hrR : r < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : C(E, E), IsOpenEmbedding h → h 0 = 0 →
      (∀ x ∈ closedBall (0 : E) R, dist (h x) (g x) < δ) →
      g '' closedBall (0 : E) r ⊆ h '' ball (0 : E) R ∧
      ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) R,
        h y = g x → dist y x < ε := by
  obtain ⟨a, ha, himage⟩ :=
    exists_pos_image_closedBall_subset_image_ball g hg hgzero r R hr hrR
  obtain ⟨b, hb, hinverse⟩ := exists_pos_perturbation_eq_image_imp_dist_lt_of_compact
    (isCompact_closedBall (0 : E) r) (isCompact_closedBall (0 : E) R)
    g g.continuous hg.injective hε
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro h hh hzero hclose
  exact ⟨himage h hh hzero (fun x hx => lt_of_lt_of_le (hclose x hx) (min_le_left a b)),
    hinverse h (fun x hx => lt_of_lt_of_le (hclose x hx) (min_le_right a b))⟩

end Smoothability
