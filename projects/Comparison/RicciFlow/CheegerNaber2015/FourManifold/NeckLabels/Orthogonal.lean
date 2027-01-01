/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.UnitLink
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Global
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Chordal

/-! Recover the orthogonal representation from the marked metric quotient cone. -/
noncomputable section
open Set Metric Filter Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : E) 1
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

private theorem exists_local_orbit_chords (Q : RoundSphereQuotient E 3) [Fintype Q.ρ.range]
    (x : S) : ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
      dist (orbitProjection Q.ρ.range a.val) (orbitProjection Q.ρ.range b.val) = dist a.val b.val :=
    by
  let c : ℝ := Fintype.card Q.ρ.range
  have hc : 0 < c := by dsimp [c]; exact_mod_cast Fintype.card_pos
  let r := 1/(4*c)
  have hr : 0 < r := by dsimp [r]; positivity
  have hsep : 4*r*c ≤ ‖x.val‖ := by
    rw [mem_sphere_zero_iff_norm.mp x.property]
    dsimp [r]; field_simp; exact le_rfl
  refine ⟨Subtype.val ⁻¹' ball x.val r,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr),?_⟩
  intro a ha b hb
  exact dist_orbitProjection_eq_on_closedBall _ (deckRange_free Q) hsep
    (ball_subset_closedBall ha) (ball_subset_closedBall hb)

/-- Restricting a marked cone isometry to unit radius and lifting the quotient covering
gives a single orthogonal map on the covering sphere. -/
theorem HasMarkedQuotientIsometry.exists_orthogonal_lift {Q D : RoundSphereQuotient E 3}
    (H : HasMarkedQuotientIsometry Q D) :
    ∃ (f : Q.Q ≃ₜ D.Q) (U : E ≃ₗᵢ[ℝ] E), ∀ x : S,
      D.proj (sphereDiffeo (n := 3) U x) = f (Q.proj x) := by
  let := deckFintype Q
  let := deckFintype D
  let q := orbitProjection Q.ρ.range 0
  let d := orbitProjection D.ρ.range 0
  obtain ⟨F,hF⟩ := H
  have hs (v : euclideanOrbitSpace Q.ρ.range) : v ∈ sphere q 1 ↔ F v ∈ sphere d 1 := by
    change dist v (orbitProjection Q.ρ.range 0) = 1 ↔ dist (F v) (orbitProjection D.ρ.range 0) = 1
    rw [← hF,F.dist_eq]
  let e : sphere q 1 ≃ₜ sphere d 1 := F.toHomeomorph.subtype hs
  let f := ((unitOrbitHomeomorph Q).trans e).trans (unitOrbitHomeomorph D).symm
  let a : S := Classical.choice (NormedSpace.sphere_nonempty_rclike ℝ (r := (1:ℝ)) zero_le_one)
  obtain ⟨b,hb⟩ := D.proj_surjective (f (Q.proj a))
  obtain ⟨L,_,hL⟩ := exists_round_homeomorph_lift Q D f a b hb
  have hproj (z : S) : orbitProjection D.ρ.range (L z).val = F (orbitProjection Q.ρ.range z.val) :=
    by
    rw [← unitOrbitHomeomorph_proj,hL]
    change ((unitOrbitHomeomorph D) ((unitOrbitHomeomorph D).symm _)).val = _
    rw [Homeomorph.apply_symm_apply]
    exact congrArg F (unitOrbitHomeomorph_proj Q z)
  have hchord (z : S) : ∃ U ∈ 𝓝 z, ∀ u ∈ U, ∀ v ∈ U, dist (L u).val (L v).val = dist u.val v.val :=
    by
    obtain ⟨U,hU,hu⟩ := exists_local_orbit_chords Q z
    obtain ⟨V,hV,hv⟩ := exists_local_orbit_chords D (L z)
    refine ⟨U ∩ L ⁻¹' V,inter_mem hU (L.continuous.continuousAt.preimage_mem_nhds hV),?_⟩
    intro u h₁ v h₂
    rw [← hv _ h₁.2 _ h₂.2,hproj,hproj,F.dist_eq,hu _ h₁.1 _ h₂.1]
  obtain ⟨U,hU⟩ := exists_orthogonal_of_local_sphere_chords L hchord
  exact ⟨f,U,fun x => (congrArg D.proj (Subtype.ext (hU x))).trans (hL x)⟩

end DifferentialGeometry.FourManifold
