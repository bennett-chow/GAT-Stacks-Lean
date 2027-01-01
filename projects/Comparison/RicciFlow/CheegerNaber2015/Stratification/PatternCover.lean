/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.RefineBallCovers
import RicciFlow.CheegerNaber2015.Stratification.ScaleWords

/-! Refining each exceptional-scale pattern and combining its actual centers. -/

noncomputable section

open Set Finset

namespace Metric

/-- The exceptional indices of a point among a finite prefix of scales. -/
def exceptionalScales {M : Type*} (good : M → ℕ → Prop) (J : ℕ) (x : M) : Finset ℕ := by
  classical
  exact (range J).filter fun i => ¬good x i

theorem mem_exceptionalScales {M : Type*} {good : M → ℕ → Prop} {J i : ℕ} {x : M} :
    i ∈ exceptionalScales good J x ↔ i < J ∧ ¬good x i := by
  classical
  simp [exceptionalScales]

/-- Cover the finite union of arbitrary classes, keeping all chosen centers in the output set. -/
theorem hasCenteredBallCover_of_finite_classes {M ι : Type*} [MetricSpace M] {U : Set M}
    (T : Finset ι) (V : ι → Set M) {r C : ℝ} (hV : ∀ i ∈ T, V i ⊆ U)
    (hall : ∀ y ∈ U, ∃ i ∈ T, y ∈ V i) (H : ∀ i ∈ T, HasCenteredBallCover (V i) r C) :
    HasCenteredBallCover U r ((T.card : ℝ) * C) := by
  classical
  choose f hf hc hn using fun i : T => H i i.property
  refine ⟨T.attach.biUnion f, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz
    exact hV i i.property (hf i hi)
  · calc
      _ ≤ ∑ i ∈ T.attach, ((f i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ T.attach, C := sum_le_sum (fun i _ => hc i)
      _ = _ := by simp
  · intro y hy
    obtain ⟨i, hi, hyi⟩ := hall y hy
    obtain ⟨x, hx, hxy⟩ := hn ⟨i, hi⟩ y hyi
    exact ⟨x, mem_biUnion.mpr ⟨_, mem_attach _ _, hx⟩, hxy⟩

/-- A uniform budget of K exceptional scales yields a polynomial prefactor and the ordinary
per-scale exponent. The conclusion counts an actual finite centered cover. -/
theorem hasCenteredBallCover_of_scale_patterns {M : Type*} [MetricSpace M] (U : Set M)
    (good : M → ℕ → Prop) (ρ : ℕ → ℝ) (J K : ℕ) {A B C : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hcount : ∀ x ∈ U, (exceptionalScales good J x).card ≤ K)
    (hbase : ∀ V ⊆ U, HasCenteredBallCover V (ρ 0) C)
    (hgood : ∀ i < J, ∀ x ∈ U, good x i → ∀ V ⊆ U ∩ ball x (ρ i),
      (∀ y ∈ V, good y i) → HasCenteredBallCover V (ρ (i + 1)) A)
    (hbad : ∀ i < J, ∀ x ∈ U, ∀ V ⊆ U ∩ ball x (ρ i), HasCenteredBallCover V (ρ (i + 1)) B) :
    HasCenteredBallCover U (ρ J) (((K + 1 : ℕ) * (J + 1 : ℕ) ^ K : ℕ) * (C * (B ^ K * A ^ J))) := by
  classical
  let V (S : Finset ℕ) := {x ∈ U | exceptionalScales good J x = S}
  let T := exceptionalScalePatterns J K
  have hsub (S : Finset ℕ) : V S ⊆ U := fun _ h => h.1
  have hall (x : M) (hx : x ∈ U) : ∃ S ∈ T, x ∈ V S := by
    refine ⟨_, mem_exceptionalScalePatterns.mpr ⟨?_, hcount x hx⟩, hx, rfl⟩
    exact fun i hi => mem_range.mpr (mem_exceptionalScales.mp hi).1
  have H (S : Finset ℕ) (hS : S ∈ T) : HasCenteredBallCover (V S) (ρ J) (C * (B ^ K * A ^ J)) := by
    let cost (i : ℕ) := if i ∈ S then B else A
    have hn (i : ℕ) : 0 ≤ cost i := by dsimp [cost]; split <;> linarith
    have hh := (hbase (V S) (hsub S)).iterate (J := J) (ρ := ρ) (B := cost) (fun i _ => hn i) (by
      intro i hi x hx
      have hu : V S ∩ ball x (ρ i) ⊆ U ∩ ball x (ρ i) := inter_subset_inter_left _ (hsub S)
      by_cases he : i ∈ S
      · simpa only [cost, ite_eq_left he] using hbad i hi x hx.1 _ hu
      · have hg (y : M) (hy : y ∈ V S) : good y i := by
          by_contra h
          exact he (hy.2 ▸ mem_exceptionalScales.mpr ⟨hi, h⟩)
        simpa only [cost, ite_eq_right he] using
          hgood i hi x hx.1 (hg x hx) _ hu (fun y h => hg y h.1))
    exact hh.mono_bound (mul_le_mul_of_nonneg_left
      (prod_scale_cost_le (mem_exceptionalScalePatterns.mp hS).2 hA hB) hC)
  apply (hasCenteredBallCover_of_finite_classes T V (fun S _ => hsub S) hall H).mono_bound
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_exceptionalScalePatterns_le J K))
    (by positivity)

end Metric
