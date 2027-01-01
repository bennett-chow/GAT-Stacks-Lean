/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffineGraphCoordinates
import HarmonicMaps.Topology.MetricSpace.FrozenImage

/-!
# Propagating clipped affine graph charts through an image

Canonical projection origins recover graph parameters from displacement from
one ambient center. A movement bound captures every source that can enter the
new clipping ball. Exact image equality and horizontal coverage then retain
one graph on the smaller base disk. No injectivity or regularity is required.
-/
open Set Metric EuclideanGeometry

namespace AffineSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P Q : AffineSubspace ℝ E) [P.direction.HasOrthogonalProjection]
  [Q.direction.HasOrthogonalProjection] [Nonempty P] [Nonempty Q]

/-- A local graph image supplies a full smaller graph and the exact part of the
ambient image inside a clipping ball. Old local coverage need only hold in the
larger ambient ball; points outside that ball require no chart representation. -/
theorem graph_image_inter_ball_eq_of_dist_le
    (b : E) (σ : E → E) (u : P.direction → P.directionᗮ)
    (g : Q.direction → Q.directionᗮ) {S : Set E} {T : Set Q.direction}
    {α β ρ R d : ℝ} :
    let F : P.direction → E := fun y => (orthogonalProjection P b : E) + (y : E) + (u y : E)
    let G : Q.direction → E := fun y => (orthogonalProjection Q b : E) + (y : E) + (g y : E)
    let U := ball (0 : P.direction) α
    let V := ball (0 : Q.direction) β
    F '' U ⊆ S → S ∩ ball b R ⊆ range F →
      (σ ∘ F) '' U = G '' T → V ⊆ T →
      (∀ z ∈ S, dist (σ z) z ≤ d) →
      ρ + d ≤ R → ρ + d ≤ α → ρ ≤ β →
      G '' V ⊆ σ '' S ∧ σ '' S ∩ ball b ρ = G '' V ∩ ball b ρ := by
  let F : P.direction → E := fun y => (orthogonalProjection P b : E) + (y : E) + (u y : E)
  let G : Q.direction → E := fun y => (orthogonalProjection Q b : E) + (y : E) + (g y : E)
  let U := ball (0 : P.direction) α
  let V := ball (0 : Q.direction) β
  dsimp only
  intro hinc hold himage hcover hmove hparent hinput houtput
  have hnew : G '' V ⊆ σ '' S := by
    rintro z ⟨y, hy, rfl⟩
    have hyT : G y ∈ G '' T := ⟨y, hcover hy, rfl⟩
    rw [← himage] at hyT
    obtain ⟨x, hx, hxy⟩ := hyT
    exact ⟨F x, hinc ⟨x, hx, rfl⟩, hxy⟩
  refine ⟨hnew, ?_⟩
  apply Subset.antisymm
  · intro z hz
    have hcapture := Set.image_inter_ball_eq_image_inter_ball_of_dist_le
      (a := b) (r := ρ) (R := min R α) hmove (le_min hparent hinput)
    rw [hcapture] at hz
    obtain ⟨⟨x, hx, rfl⟩, hσx⟩ := hz
    have hxR : x ∈ ball b R := by
      change dist x b < R
      exact lt_of_lt_of_le hx.2 (min_le_left _ _)
    obtain ⟨y, rfl⟩ := hold ⟨hx.1, hxR⟩
    have hyU : y ∈ U := by
      change dist y 0 < α
      rw [dist_zero_right]
      exact (P.norm_tangent_le_dist_graph_point b y (u y)).trans_lt
        (lt_of_lt_of_le hx.2 (min_le_right _ _))
    have hyimage : σ (F y) ∈ G '' T := by
      rw [← himage]
      exact ⟨y, hyU, rfl⟩
    obtain ⟨η, _hηT, hη⟩ := hyimage
    have hηV : η ∈ V := by
      change dist η 0 < β
      rw [dist_zero_right]
      calc
        ‖η‖ ≤ dist (G η) b := Q.norm_tangent_le_dist_graph_point b η (g η)
        _ = dist (σ (F y)) b := by rw [hη]
        _ < ρ := hσx
        _ ≤ β := houtput
    exact ⟨⟨η, hηV, hη⟩, hσx⟩
  · exact inter_subset_inter_left _ hnew

end AffineSubspace
