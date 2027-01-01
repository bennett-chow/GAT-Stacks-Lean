/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedWholeLink
import DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates

/-! # Compact stereographic disks with a shared angular basepoint -/
open Set Metric Filter Manifold Function
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
noncomputable section
namespace BryantBlueprint.SphericalEnd
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S" => BryantLaw.RoundLink
local notation "I₃" => 𝓡 3
private local instance : Fact (Module.finrank ℝ BryantLaw.LinkAmbient = 3 + 1) := ⟨by simp⟩

private theorem compact_disk_in_angular_chart (q p : S) (hqp : q ≠ p)
    (K : Set S) (hK : IsCompact K) (hKp : p ∉ K) :
    ∃ a : E₃ → S, IsLocalDiffeomorph I₃ I₃ ∞ a ∧ a 0 = q ∧
      ∃ r > 0, K ⊆ a '' closedBall 0 r := by
  let E := stereographic' 3 p
  let T := translateDiffeomorph (E q)
  let a := E.symm ∘ T
  have hsrc {x : S} (hx : x ≠ p) : x ∈ E.source := by
    change x ∈ (stereographic' 3 p).source
    simpa using hx
  have hKsub : K ⊆ E.source := fun x hx => hsrc (fun h => hKp (h ▸ hx))
  let u := fun x : S => E x - E q
  have hu : ContinuousOn u K := (E.continuousOn.mono hKsub).sub continuousOn_const
  obtain ⟨r, hr, hball⟩ := (hK.image_of_continuousOn hu).isBounded.subset_ball_lt 0 (0 : E₃)
  refine ⟨a, fun x => IsLocalDiffeomorphAt.comp (K := I₃) (M := E₃) (N := E₃) (P := S)
    (T.isLocalDiffeomorph x) (stereographicInverse_isLocalDiffeomorph p _),
    ?_, r, hr, ?_⟩
  · change E.symm (0 + E q) = q
    rw [zero_add]
    exact E.left_inv (hsrc hqp)
  · intro x hx
    refine ⟨u x, ball_subset_closedBall (hball ⟨x, hx, rfl⟩), ?_⟩
    change E.symm (E x - E q + E q) = x
    rw [sub_add_cancel]
    exact E.left_inv (hKsub hx)

/-- Two compact images of Euclidean disks cover the round three-sphere.
Both local diffeomorphisms send the coordinate origin to the same prescribed
angular basepoint. Their angular derivatives can therefore be unrelated. -/
theorem exists_centered_angular_disks (q p p' : S) (hqp : q ≠ p) (hqp' : q ≠ p')
    (hpp : p ≠ p') :
    ∃ a b : E₃ → S, IsLocalDiffeomorph I₃ I₃ ∞ a ∧ IsLocalDiffeomorph I₃ I₃ ∞ b ∧
      a 0 = q ∧ b 0 = q ∧ ∃ r > 0, ∀ x,
        x ∈ a '' closedBall 0 r ∨ x ∈ b '' closedBall 0 r := by
  let δ := dist p p' / 3
  have hδ : 0 < δ := div_pos (dist_pos.mpr hpp) (by norm_num)
  let K := {x : S | δ ≤ dist x p}
  let L := {x : S | δ ≤ dist x p'}
  have hK : IsCompact K :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hL : IsCompact L :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hp : p ∉ K := by simpa [K] using hδ.not_ge
  have hp' : p' ∉ L := by simpa [L] using hδ.not_ge
  obtain ⟨a, ha, ha₀, r, hr, hA⟩ := compact_disk_in_angular_chart q p hqp K hK hp
  obtain ⟨b, hb, hb₀, r', _, hB⟩ := compact_disk_in_angular_chart q p' hqp' L hL hp'
  refine ⟨a, b, ha, hb, ha₀, hb₀, max r r', hr.trans_le (le_max_left ..), ?_⟩
  intro x
  by_cases hx : x ∈ K
  · exact Or.inl (image_mono (closedBall_subset_closedBall (le_max_left r r')) (hA hx))
  · have hy : x ∈ L := by
      change δ ≤ dist x p'
      change ¬ δ ≤ dist x p at hx
      have H := dist_triangle p x p'
      rw [dist_comm p x] at H
      dsimp only [δ] at *
      linarith
    exact Or.inr (image_mono (closedBall_subset_closedBall (le_max_right r r')) (hB hy))

end BryantBlueprint.SphericalEnd
