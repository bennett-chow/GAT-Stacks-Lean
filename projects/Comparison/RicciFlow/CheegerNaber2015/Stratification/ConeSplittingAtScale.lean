/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.ScaledSymmetry

/-! Finite-error cone splitting at every positive observation radius on the original space. -/

noncomputable section

open Set
open scoped NNReal

universe u v w

namespace Metric

theorem HasBallNet.map_similarity {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {p : X} {r s : ℝ} {N : ℕ} (H : HasBallNet p r s N) (e : X ≃ Y) {c : ℝ} (hc : 0 < c)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y) {R t : ℝ} (hR : R = c * r) (ht : t = c * s) :
    HasBallNet (e p) R t N := by
  obtain ⟨F, hF, hd⟩ := H
  let f := closedBallSimilarityEquiv e hc he p hR
  refine ⟨F.map f.toEmbedding, (Finset.card_map _).trans_le hF, fun y => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hd (f.symm y)
  refine ⟨f x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
  calc
    dist y (f x) = dist (f (f.symm y)) (f x) := by rw [f.apply_symm_apply]
    _ = c * dist (f.symm y) x := he _ _
    _ < t := (mul_lt_mul_of_pos_left hxy hc).trans_eq ht.symm

/-- The tolerance is independent of the positive radius r. A radius-3r ball in the original
space has a mesh-sr net of cardinal at most N(s). Both original maps have error εr. -/
theorem exists_coneSplitting_tolerance_at_scale (k : ℕ) (N : ℝ → ℕ) {L τ ψ : ℝ}
    (hL : 2 < L) (hτ : 0 < τ) (hψ : 0 < ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ψ ∧
      ∀ (M : Type u) [MetricSpace M] [ProperSpace M] (p q : M) (r : ℝ≥0) (_ : 0 < r),
      dist q p ≤ r → (∀ s > 0, HasBallNet p (3 * r) (s * r) (N s)) →
      ∀ (A : Type v) [MetricSpace A] [CompactSpace A] (B : Type w) [MetricSpace B] [CompactSpace B]
      (F : closedBall (SplitCone.vertex : SplitCone k A) (L * r) → closedBall p (L * r))
      (G : closedBall (EuclideanCone.vertex : EuclideanCone B) (L * r) → closedBall q (L * r)),
      IsBasedBallApproximation (mul_nonneg (by linarith) r.property) F (ε * r) →
      IsBasedBallApproximation (mul_nonneg (by linarith) r.property) G (ε * r) →
      (∀ a (ha : SplitCone.axis a ∈ closedBall (SplitCone.vertex : SplitCone k A) (L * r)),
        τ * r ≤ dist (F ⟨SplitCone.axis a, ha⟩).val q) →
      IsQuantitativelySymmetric (k + 1) ψ r p := by
  obtain ⟨ε, hε, hεψ, H⟩ := exists_coneSplitting_ballMap_tolerance.{u,v,w} k N hL hτ hψ
  refine ⟨ε, hε, hεψ, ?_⟩
  intro M mM cM p q r hr hpq hnet A mA cA B mB cB F G hf hg haxis
  let c : Ioi (0 : ℝ) := ⟨(r : ℝ)⁻¹, inv_pos.mpr hr⟩
  let j := RescaledSpace.equiv c M
  have hj (a b : M) : dist (j a) (j b) = c.val * dist a b := rfl
  have hcr : c.val * r = 1 := inv_mul_cancel₀ (show (r : ℝ) ≠ 0 from (show (0 : ℝ) < r from hr).ne')
  have hmul (t : ℝ) : t = c.val * (t * r) := by rw [mul_left_comm, hcr, mul_one]
  have hdist : dist (j q) (j p) ≤ 1 := (hj q p).trans_le
    ((mul_le_mul_of_nonneg_left hpq c.property.le).trans_eq hcr)
  have hn (s : ℝ) (hs : 0 < s) : HasBallNet (j p) 3 s (N s) :=
    (hnet s hs).map_similarity j c.property hj (hmul 3) (hmul s)
  let f := SplitCone.dilationEquiv k A c c.property
  let g : EuclideanCone B ≃ EuclideanCone B :=
    Equiv.ofBijective _ (EuclideanCone.bijective_dilate c.val c.property)
  have hfd := SplitCone.dist_dilate (k := k) (Z := A) c.val c.property
  have hgd := EuclideanCone.dist_dilate (Y := B) c.val c.property
  have hfs := hf.scale _ f j c.property hfd hj (SplitCone.dilate_vertex _ _) rfl (hmul L)
  have hgs := hg.scale _ g j c.property hgd hj rfl rfl (hmul L)
  rw [← hmul ε] at hfs hgs
  apply isQuantitativelySymmetric_of_similarity c.property j hj (s := 1) (by simpa using hcr.symm)
  exact H _ (j p) (j q) hdist hn A B _ _ hfs hgs
    (SplitCone.scaled_axis_separation c.property j hj (hmul L) hcr F haxis)

end Metric
