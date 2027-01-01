/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.NestedCutoffScale
import Mathlib.Data.Set.Card

/-!
# Active scales in a nested finite partition

At a fixed point, positive partition weights can occur only at adjacent
levels. For geometrically decreasing scale values, every active level is
therefore comparable with their weighted average, independently of the stage.
-/
open Set
noncomputable section
variable {X : Type*}

/-- Once a cutoff is one at a point, every later finite scale is bounded
above by that cutoff's own scale. This includes earlier-level cover centers. -/
theorem nestedCutoffScale_le_of_cutoff_eq_one {c : ℕ → ℝ} {S : ℕ → X → ℝ}
    (hc : Antitone c) {x : X} (hS : ∀ i, S i x ∈ Icc (0 : ℝ) 1)
    (hm : Antitone (fun i => S i x)) {β n : ℕ} (hβn : β ≤ n) (hβ : S β x = 1) :
    nestedCutoffScale c S n x ≤ c (β + 1) := by
  have h := antitone_nestedCutoffScale hc x (fun i => (hS i).1) hβn
  dsimp only at h
  have hone (i : ℕ) (hi : i ≤ β) : S i x = 1 := by
    apply le_antisymm (hS i).2
    rw [← hβ]
    exact hm hi
  rw [nestedCutoffScale_eq_of_cutoffs_eq c S β x 1 hone] at h
  simpa only [sub_self, mul_zero, zero_add, mul_one] using h

private theorem cutoff_lt_one_of_weight_pos {S : ℕ → X → ℝ} {x : X}
    (hS : ∀ i, S i x ≤ 1) {n : ℕ} (i : Fin (n + 2))
    (hi : 0 < nestedCutoffWeight S n i x) (hin : (i : ℕ) ≤ n) : S i x < 1 := by
  revert hi hin
  refine Fin.cases ?_ (fun j => ?_) i
  · intro hi _hin
    rw [nestedCutoffWeight_zero] at hi
    change S 0 x < 1
    linarith
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _hi hin
      simp only [Fin.val_succ, Fin.val_last] at hin
      omega
    · intro hi _hin
      rw [nestedCutoffWeight_middle] at hi
      change S ((j : ℕ) + 1) x < 1
      linarith [hS j]

private theorem cutoff_pos_of_weight_pos {S : ℕ → X → ℝ} {x : X}
    (hS : ∀ i, 0 ≤ S i x) {n : ℕ} (i : Fin (n + 2))
    (hi : 0 < nestedCutoffWeight S n i x) (hi0 : 0 < (i : ℕ)) :
    0 < S ((i : ℕ) - 1) x := by
  revert hi hi0
  refine Fin.cases ?_ (fun j => ?_) i
  · intro _hi hi0
    simp only [Fin.val_zero, lt_self_iff_false] at hi0
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro hi _hi0
      simpa only [Fin.succ_last, nestedCutoffWeight_last, Fin.val_last,
        Nat.add_sub_cancel, Nat.succ_sub_one] using hi
    · intro hi _hi0
      rw [nestedCutoffWeight_middle] at hi
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
      linarith [hS (j + 1)]

/-- Positive weights in a nested partition have indices at distance at most
one. This includes the background and terminal weights. -/
theorem nestedCutoffWeight_pos_indices {S : ℕ → X → ℝ} {x : X}
    (hS : ∀ i, S i x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ i, 0 < S (i + 1) x → S i x = 1)
    {n : ℕ} {i j : Fin (n + 2)}
    (hi : 0 < nestedCutoffWeight S n i x) (hj : 0 < nestedCutoffWeight S n j x) :
    (i : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (i : ℕ) + 1 := by
  have hm : Antitone (fun i => S i x) := by
    apply antitone_nat_of_succ_le
    intro k
    rcases (hS (k + 1)).1.eq_or_lt with hz | hp
    · rw [← hz]
      exact (hS k).1
    · rw [hnest k hp]
      exact (hS (k + 1)).2
  have hbound (i j : Fin (n + 2)) (hi : 0 < nestedCutoffWeight S n i x)
      (hj : 0 < nestedCutoffWeight S n j x) : (j : ℕ) ≤ (i : ℕ) + 1 := by
    by_contra hnot
    have hij : (i : ℕ) + 2 ≤ j := by omega
    have hin : (i : ℕ) ≤ n := by omega
    have hi1 := cutoff_lt_one_of_weight_pos (fun k => (hS k).2) i hi hin
    have hjp := cutoff_pos_of_weight_pos (fun k => (hS k).1) j hj (by omega)
    have hip : 0 < S ((i : ℕ) + 1) x := hjp.trans_le (hm (by omega))
    rw [hnest i hip] at hi1
    exact lt_irrefl _ hi1
  exact ⟨hbound j i hj hi, hbound i j hi hj⟩

/-- The smoothed scale is within one geometric scale factor of every level
with positive weight. Neither bound depends on the number of stages. -/
theorem nestedCutoffScale_mem_Icc_of_weight_pos {S : ℕ → X → ℝ} {x : X}
    (hS : ∀ i, S i x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ i, 0 < S (i + 1) x → S i x = 1)
    {c : ℕ → ℝ} (hc : Antitone c) {q : ℝ} (hq : 0 < q)
    (hstep : ∀ i, c (i + 1) = q * c i) {n : ℕ} {i : Fin (n + 2)}
    (hi : 0 < nestedCutoffWeight S n i x) :
    nestedCutoffScale c S n x ∈ Icc (q * c i) (c i / q) := by
  have hm : Antitone (fun i => S i x) := by
    apply antitone_nat_of_succ_le
    intro k
    rcases (hS (k + 1)).1.eq_or_lt with hz | hp
    · rw [← hz]
      exact (hS k).1
    · rw [hnest k hp]
      exact (hS (k + 1)).2
  apply nestedCutoffScale_mem_Icc_of_active hS hm c n
  intro j hj
  obtain ⟨hij, hji⟩ := nestedCutoffWeight_pos_indices hS hnest hi hj
  constructor
  · rw [← hstep]
    exact hc hji
  · apply (le_div_iff₀ hq).mpr
    rw [mul_comm, ← hstep]
    exact hc hij

/-- The same comparison holds on the closed support of a partition weight.
This includes boundary points needed when estimating its derivatives. -/
theorem nestedCutoffScale_mem_Icc_on_tsupport [TopologicalSpace X]
    {S : ℕ → X → ℝ} (hcont : ∀ i, Continuous (S i))
    (hS : ∀ i x, S i x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ i x, x ∈ tsupport (S (i + 1)) → S i =ᶠ[nhds x] (fun _ => 1))
    {c : ℕ → ℝ} (hc : Antitone c) {q : ℝ} (hq : 0 < q)
    (hstep : ∀ i, c (i + 1) = q * c i) (n : ℕ) (i : Fin (n + 2))
    {x : X} (hx : x ∈ tsupport (nestedCutoffWeight S n i)) :
    nestedCutoffScale c S n x ∈ Icc (q * c i) (c i / q) := by
  have hscale : Continuous (nestedCutoffScale c S n) := by
    unfold nestedCutoffScale
    fun_prop
  apply closure_minimal _ (isClosed_Icc.preimage hscale) hx
  intro z hz
  have hnonneg := nestedCutoffWeight_nonneg (fun k => hS k z)
    (antitone_of_nested_cutoffs hS hnest z) n i
  have hp : 0 < nestedCutoffWeight S n i z := lt_of_le_of_ne hnonneg (Ne.symm hz)
  exact nestedCutoffScale_mem_Icc_of_weight_pos (fun k => hS k z)
    (fun k hk => (hnest k z (subset_tsupport _ hk.ne')).eq_of_nhds) hc hq hstep hp

/-- Neighborhood nesting keeps even closed supports of nonadjacent weights
disjoint. This is stronger than the pointwise positive-weight statement. -/
theorem nestedCutoffWeight_tsupport_indices [TopologicalSpace X]
    {S : ℕ → X → ℝ} (hS : ∀ i x, S i x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ i x, x ∈ tsupport (S (i + 1)) → S i =ᶠ[nhds x] (fun _ => 1))
    {n : ℕ} {i j : Fin (n + 2)} {x : X}
    (hi : x ∈ tsupport (nestedCutoffWeight S n i))
    (hj : x ∈ tsupport (nestedCutoffWeight S n j)) :
    (i : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (i : ℕ) + 1 := by
  have hm (z : X) := antitone_of_nested_cutoffs hS hnest z
  have hSm : Antitone (fun k => tsupport (S k)) := by
    apply antitone_nat_of_succ_le
    intro k z hz
    apply subset_tsupport
    change S k z ≠ 0
    rw [(hnest k z hz).eq_of_nhds]
    exact one_ne_zero
  have hsub (j : Fin (n + 2)) (hj0 : 0 < (j : ℕ)) :
      tsupport (nestedCutoffWeight S n j) ⊆ tsupport (S ((j : ℕ) - 1)) := by
    apply closure_mono
    intro z hz
    have hp := lt_of_le_of_ne (nestedCutoffWeight_nonneg (fun k => hS k z) (hm z) n j)
      (Ne.symm hz)
    exact (cutoff_pos_of_weight_pos (fun k => (hS k z).1) j hp hj0).ne'
  have hbound (i j : Fin (n + 2)) (hi : x ∈ tsupport (nestedCutoffWeight S n i))
      (hj : x ∈ tsupport (nestedCutoffWeight S n j)) : (j : ℕ) ≤ (i : ℕ) + 1 := by
    by_contra hnot
    have hij : (i : ℕ) + 2 ≤ j := by omega
    have hin : (i : ℕ) ≤ n := by omega
    have hsupport : x ∈ tsupport (S ((i : ℕ) + 1)) :=
      hSm (by omega) (hsub j (by omega) hj)
    have hzero : nestedCutoffWeight S n i =ᶠ[nhds x] 0 := by
      filter_upwards [hnest i x hsupport] with z hz
      change nestedCutoffWeight S n i z = 0
      by_contra hne
      have hp := lt_of_le_of_ne (nestedCutoffWeight_nonneg (fun k => hS k z) (hm z) n i)
        (Ne.symm hne)
      have hlt := cutoff_lt_one_of_weight_pos (fun k => (hS k z).2) i hp hin
      rw [hz] at hlt
      exact lt_irrefl _ hlt
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hi
  exact ⟨hbound j i hj hi, hbound i j hi hj⟩

/-- The closed supports of the level weights have overlap at most two,
uniformly in the number of stages. -/
theorem ncard_nestedCutoffWeight_tsupport_le_two [TopologicalSpace X]
    {S : ℕ → X → ℝ} (hS : ∀ i x, S i x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ i x, x ∈ tsupport (S (i + 1)) → S i =ᶠ[nhds x] (fun _ => 1))
    (n : ℕ) (x : X) : {i : Fin (n + 2) | x ∈ tsupport (nestedCutoffWeight S n i)}.ncard ≤ 2 := by
  by_contra hnot
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ :=
    (Set.two_lt_ncard_iff (Set.toFinite _)).mp (Nat.lt_of_not_ge hnot)
  obtain ⟨hij₁, hij₂⟩ := nestedCutoffWeight_tsupport_indices hS hnest hi hj
  obtain ⟨hik₁, hik₂⟩ := nestedCutoffWeight_tsupport_indices hS hnest hi hk
  obtain ⟨hjk₁, hjk₂⟩ := nestedCutoffWeight_tsupport_indices hS hnest hj hk
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hik' : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
  have hjk' : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
  omega
