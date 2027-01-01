/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.StratumBallCover
import RicciFlow.Geometry.Metric.EuclideanCone.ModelPrecompactness

/-! Refining covers with centers in a fixed stratum subset, including at exceptional scales. -/

noncomputable section

open Set

namespace Metric

variable {M : Type*} [MetricSpace M] {U : Set M} {p : M} {R r C D : ℝ}

/-- Select one actual point per occupied ambient net cell. This applies to arbitrary subsets. -/
theorem HasBallNet.centered_cover {N : ℕ} (h : HasBallNet p R r N) (hU : U ⊆ closedBall p R) :
    HasCenteredBallCover U (2 * r) N := by
  classical
  obtain ⟨T, hT, hnet⟩ := h
  let Q (x : closedBall p R) := ∃ y ∈ U, dist y x.val < r
  let J := T.filter Q
  have hrep (x : J) : ∃ y ∈ U, dist y x.val.val < r := (Finset.mem_filter.mp x.property).2
  choose f hf hd using hrep
  refine ⟨J.attach.image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact hf x
  · exact Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_attach.le.trans
      ((Finset.card_filter_le ..).trans hT)))
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hnet ⟨y, hU hy⟩
    let z : J := ⟨x, Finset.mem_filter.mpr ⟨hx, y, hy, hxy⟩⟩
    refine ⟨f z, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
    have h₁ : dist y x.val < r := hxy
    have h₂ : dist x.val (f z) < r := (dist_comm _ _).trans_lt (hd z)
    exact (dist_triangle y x.val (f z)).trans_lt (by linarith)

theorem HasCenteredBallCover.mono_radius (h : HasCenteredBallCover U r C) (hr : r ≤ R) :
    HasCenteredBallCover U R C := by
  obtain ⟨T, hT, hc, hn⟩ := h
  refine ⟨T, hT, hc, fun y hy => ?_⟩
  obtain ⟨x, hx, hd⟩ := hn y hy
  exact ⟨x, hx, hd.trans_le hr⟩

/-- Refinement multiplies counts by the uniform local bound and keeps the centers in U. -/
theorem HasCenteredBallCover.refine (h : HasCenteredBallCover U R C) (hD : 0 ≤ D)
    (H : ∀ x ∈ U, HasCenteredBallCover (U ∩ ball x R) r D) :
    HasCenteredBallCover U r (C * D) := by
  classical
  obtain ⟨T, hT, hc, hn⟩ := h
  choose t ht hcard hcov using fun x : T => H x (hT x.property)
  let V := T.attach.biUnion t
  have hV : (V.card : ℝ) ≤ ∑ x ∈ T.attach, ((t x).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  refine ⟨V, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hz
    exact (ht x hx).1
  · calc
      _ ≤ _ := hV
      _ ≤ ∑ _x ∈ T.attach, D := Finset.sum_le_sum (fun x _ => hcard x)
      _ = (T.card : ℝ) * D := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hD
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hn y hy
    obtain ⟨z, hz, hd⟩ := hcov ⟨x, hx⟩ y ⟨hy, hxy⟩
    exact ⟨z, Finset.mem_biUnion.mpr ⟨_, Finset.mem_attach _ _, hz⟩, hd⟩

/-- Iterating the actual local covers costs precisely the product of their cardinality bounds. -/
theorem HasCenteredBallCover.iterate {ρ B : ℕ → ℝ} {J : ℕ} (h : HasCenteredBallCover U (ρ 0) C)
    (hB : ∀ i < J, 0 ≤ B i)
    (H : ∀ i < J, ∀ x ∈ U, HasCenteredBallCover (U ∩ ball x (ρ i)) (ρ (i + 1)) (B i)) :
    HasCenteredBallCover U (ρ J) (C * ∏ i ∈ Finset.range J, B i) := by
  induction J with
  | zero => simpa using h
  | succ j ih =>
    have h₀ := ih (fun i hi => hB i (by omega)) (fun i hi => H i (by omega))
    simpa only [Finset.prod_range_succ, ← mul_assoc] using h₀.refine (hB j (by omega))
      (H j (by omega))

end Metric
