/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Projection
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.DeckGroup
import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.RoundGroup

/-! Exact equivariance of the actual smooth overlap lift in the gauge of its orthogonal limit. -/
noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {Q D : RoundSphereQuotient E 3}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
  {e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞}
  {l r η ε : ℝ} {K : Set E} {A : E ≃ₗᵢ[ℝ] E} {F : E → E}

/-- Two lifts of the same quotient transition within a deck-injective ball must coincide.
Consequently the actual overlap lift obeys the deck relation of the one orthogonal map. -/
theorem IsAlignedShellTransition.deck_on_closed_annulus
    (H : IsAlignedShellTransition Q D e e' l r K η ε A F) {a d : ℝ}
    (ha : η < a) (hη : 0 ≤ η) (hl : l < a) (hr : d < r)
    (hK : ∀ x : E, ‖x‖ ∈ Icc a d → x ∈ K) (hsep : 4 * η * Nat.card D.Γ ≤ a)
    (γ : Q.Γ) (δ : D.Γ) (hδ : ∀ v, A (Q.ρ γ v) = D.ρ δ (A v)) :
    ∀ x : E, ‖x‖ ∈ Icc a d → F (Q.ρ γ x) = D.ρ δ (F x) := by
  let := deckFintype D
  have hU (x : E) (hx : ‖x‖ ∈ Icc a d) : x ∈ openCartesianAnnulus l r :=
    ⟨hl.trans_le hx.1,hx.2.trans_lt hr⟩
  have hn (x : E) (hx : ‖x‖ ∈ Icc a d) : x ≠ 0 :=
    norm_pos_iff.mp ((hη.trans_lt ha).trans_le hx.1)
  have hn' (x : E) (hx : ‖x‖ ∈ Icc a d) : F x ≠ 0 := by
    intro h
    have hv := (H.close x (hK x hx)).1
    rw [h,zero_sub,norm_neg,A.norm_map] at hv
    linarith [hx.1]
  intro x hx
  let z := Q.ρ γ x
  have hz : ‖z‖ ∈ Icc a d := by simpa only [z,LinearIsometryEquiv.norm_map] using hx
  have hproj : roundShellCover D (F z) = roundShellCover D (D.ρ δ (F x)) := by
    rw [roundShellCover_deck D δ (hn' x hx),(H.transition _ (hU _ hz)).1,
      (H.transition _ (hU x hx)).1,show roundShellCover Q z = _ from
        roundShellCover_deck Q γ (hn x hx)]
  have he := (roundShellCover_eq_iff_orbitProjection_eq D (hn' z hz)
    (by simpa using hn' x hx)).mp hproj
  have hcard : Nat.card D.Γ = Fintype.card D.ρ.range :=
    (round_action_card_range D).trans Nat.card_eq_fintype_card
  have hs : 4 * η * Fintype.card D.ρ.range ≤ ‖A z‖ := by
    rw [← hcard,A.norm_map]
    exact hsep.trans hz.1
  have h₁ : F z ∈ closedBall (A z) η := by
    simpa only [mem_closedBall,dist_eq_norm] using (H.close z (hK z hz)).1.le
  have h₂ : D.ρ δ (F x) ∈ closedBall (A z) η := by
    change dist (D.ρ δ (F x)) (A (Q.ρ γ x)) ≤ η
    rw [hδ,(D.ρ δ).dist_map,dist_eq_norm]
    exact (H.close x (hK x hx)).1.le
  apply dist_eq_zero.mp
  rw [← dist_orbitProjection_eq_on_closedBall _ (deckRange_free D) hs h₁ h₂,he,dist_self]

end DifferentialGeometry.FourManifold
