/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.CorrespondenceBalls
import RicciFlow.CheegerNaber2015.RicciLimits.ConeAxis

/-! Recover the off-axis transverse point from the two original metric-ball comparisons. -/

noncomputable section

open Set WithLp

namespace Metric.BallCorrespondence

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {p : X} {q : Y} {T ε : ℝ}

/-- A GH approximation of closed balls gives a based correspondence. The basepoint is allowed
the same error as the image density. Every related point stays close to the original map. -/
def ofBallMap (hT : 0 ≤ T) (hε : 0 ≤ ε) (f : closedBall p T → closedBall q T)
    (hc : dist (f ⟨p, mem_closedBall_self hT⟩).val q ≤ ε)
    (hd : ∀ a b, |dist (f a) (f b) - dist a b| ≤ ε)
    (hn : ∀ y, ∃ x, dist (f x) y ≤ ε) : BallCorrespondence p q T (3 * ε) where
  rel x y := ∃ hx : x ∈ closedBall p T, dist (f ⟨x, hx⟩).val y ≤ ε
  center := ⟨mem_closedBall_self hT, hc⟩
  distortion := by
    rintro x a y b ⟨hx, hxa⟩ ⟨hy, hyb⟩
    have hh := hd ⟨x, hx⟩ ⟨y, hy⟩
    have h₂ := dist_dist_dist_le (f ⟨x, hx⟩).val (f ⟨y, hy⟩).val a b
    rw [Real.dist_eq] at h₂
    change |dist (f ⟨x, hx⟩).val (f ⟨y, hy⟩).val - dist x y| ≤ ε at hh
    have h₃ := abs_le.mp hh
    have h₄ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  cover_left x hx := ⟨f ⟨x, hx⟩, hx, (dist_self _).le.trans hε⟩
  cover_right y hy := by
    obtain ⟨x, hx⟩ := hn ⟨y, hy⟩
    exact ⟨x, x.property, hx⟩

end Metric.BallCorrespondence

namespace Metric.SplitCone

variable {k : ℕ} {A B X : Type*} [MetricSpace A] [MetricSpace B] [MetricSpace X]

theorem dist_axisFoot (z : SplitCone k A) : dist z (axis z.fst) = z.snd.radius := by
  apply (sq_eq_sq₀ dist_nonneg (EuclideanCone.radius_nonneg _)).mp
  simp [prod_dist_sq_eq_of_L2, axis]

theorem dist_axisFoot_vertex_le (z : SplitCone k A) : dist (axis z.fst : SplitCone k A) vertex ≤
    dist z vertex := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_vertex_sq, dist_vertex_sq]
  change ‖z.fst‖ ^ 2 + (0 : ℝ) ^ 2 ≤ ‖z.fst‖ ^ 2 + z.snd.radius ^ 2
  linarith [sq_nonneg z.snd.radius]

/-- On B₁ an off-axis marked point in the original space supplies the second cone chart
on the model itself. The comparison radius L can be any number greater than two. -/
theorem exists_offAxis_model_witness {p q : X} {L τ δ : ℝ} (hL : 2 < L)
    (hpq : dist q p ≤ 1) (hδ : δ ≤ (L - 2) / 8) (hτ : δ ≤ τ / 2)
    (F : BallCorrespondence (vertex : SplitCone k A) p L δ)
    (G : BallCorrespondence q (vertex : SplitCone 0 B) L δ)
    (hoff : ∀ a : EuclideanSpace ℝ (Fin k), ∀ y, F.rel (axis a) y → τ ≤ dist y q) :
    ∃ z : SplitCone k A, dist z vertex ≤ 1 + (L - 2) / 8 ∧ τ / 2 ≤ z.snd.radius ∧
      Nonempty (BallCorrespondence z (vertex : SplitCone 0 B) (1 + 4 * ((L - 2) / 8))
        (2 * δ)) := by
  obtain ⟨z, hz⟩ := F.cover_right q (hpq.trans (by linarith))
  have hdz := (abs_le.mp (F.distortion hz F.center)).2
  have hz₁ : dist z vertex ≤ 1 + (L - 2) / 8 := by linarith
  have hmem : axis z.fst ∈ closedBall (vertex : SplitCone k A) L :=
    (dist_axisFoot_vertex_le z).trans (hz₁.trans (by linarith))
  obtain ⟨y, hy⟩ := F.cover_left _ hmem
  have hdy := (abs_le.mp (F.distortion hy hz)).1
  rw [dist_comm (axis z.fst) z, dist_axisFoot] at hdy
  have hoff' := hoff z.fst y hy
  let t := (L - 2) / 8
  have ht : 0 < t := by dsimp [t]; linarith
  let H := F.recenter hz (r := 1 + 6 * t)
    (by dsimp [t]; linarith) (by dsimp [t]; linarith)
  refine ⟨z, hz₁, by linarith, ⟨?_⟩⟩
  have hc := H.compOn G (r := 1 + 4 * t) (by linarith) (by dsimp [t]; linarith)
    (by dsimp [t]; linarith) (by dsimp [t]; linarith)
  exact hc.weaken le_rfl (by linarith)

end Metric.SplitCone
