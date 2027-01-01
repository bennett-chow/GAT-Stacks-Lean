/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite estimates in the ALE curvature argument

These calculations use homological ranks and rotation data as inputs.
The covering argument works for a possibly infinite family of balls.
-/

namespace RicciFlow.Geometry.ALECurvature

/-- For the map from the sum of the groups of orders two and eight to the group
of order four, the generator one has no lift annihilated by four. -/
theorem no_four_torsion_lift :
    ∀ (x : ZMod 2) (y : ZMod 8), 4 * y = 0 →
      2 * (x.val : ZMod 4) + (y.val : ZMod 4) ≠ 1 := by
  decide

/-- In the rational ball calculation, the two rank identities imply that an
odd first Betti number of the boundary forces positive intersection rank. -/
theorem positive_rank {a b c d u : ℕ} (euler : b = a + c)
    (pair : u + d + c = b + a) (odd : Odd u) : 0 < d := by
  obtain ⟨k, hk⟩ := odd
  omega

/-- The cotangent sum in a single quaternionic factor, after removing the
identity and its negative, exceeds the signature bound for group order above four. -/
theorem defect_gap {ι : Type*} [Fintype ι] (t : ι → ℝ) (neg : Equiv.Perm ι)
    (unit : ∀ i, |t i| < 1) (flip : ∀ i, t (neg i) = -t i)
    {q : ℝ} (count : (Fintype.card ι : ℝ) = q - 2) (large : 4 < q) :
    2 / 3 * (1 - 1 / q) < (∑ i, (1 + t i) / (1 - t i)) / q := by
  let w := fun i => (1 + t i) / (1 - t i)
  have lower : ∑ _ : ι, (2 : ℝ) ≤ ∑ i, (w i + w (neg i)) := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hl, hu⟩ := abs_lt.mp (unit i)
    have hp : 0 < 1 + t i := by linarith
    have hm : 0 < 1 - t i := by linarith
    dsimp [w]
    rw [flip, sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp
    nlinarith [sq_nonneg (t i)]
  rw [Finset.sum_add_distrib, Equiv.sum_comp, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, count] at lower
  have hq : 0 < q := by linarith
  change _ < (∑ i, w i) / q
  field_simp
  linarith

/-- Count a finite family by summing the available ranks over the detecting fields. -/
theorem mixed_count {ι κ : Type*} (s : Finset ι) (k : Finset κ)
    (d : ι → κ → ℕ) (b : κ → ℕ) (detect : ∀ i ∈ s, ∃ p ∈ k, 0 < d i p)
    (bound : ∀ p ∈ k, ∑ i ∈ s, d i p ≤ b p) :
    s.card ≤ ∑ p ∈ k, b p := by
  calc
    s.card = ∑ _ ∈ s, 1 := by simp
    _ ≤ ∑ i ∈ s, ∑ p ∈ k, d i p := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨p, hp, h⟩ := detect i hi
      exact h.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)
    _ = ∑ p ∈ k, ∑ i ∈ s, d i p := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum bound

/-- Finite packing forces a finite selection even for an infinite set of
centers. The covering scale at each center is measured by its own radius. -/
theorem select_centers {X : Type*} [PseudoMetricSpace X] (s : Set X) (r : X → ℝ)
    {δ : ℝ} (pos : 0 < δ) (lower : ∀ x ∈ s, δ ≤ r x) (K : ℕ)
    (pack : ∀ F : Finset X, (∀ x ∈ F, x ∈ s) →
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r x + r y ≤ dist x y) → F.card ≤ K) :
    ∃ S : Finset X, S.card ≤ K ∧ (∀ x ∈ S, x ∈ s) ∧
      ∀ x ∈ s, ∃ y ∈ S, dist x y ≤ 3 * r x := by
  classical
  induction K generalizing s with
  | zero =>
    refine ⟨∅, by simp, by simp, ?_⟩
    intro x hx
    have h := pack {x} (by simpa) (by simp)
    simp at h
  | succ K ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp, by simp, by simp⟩
    have ne := hs.image r
    have lo : δ ≤ sInf (r '' s) := le_csInf ne (by
      rintro _ ⟨x, hx, rfl⟩
      exact lower x hx)
    obtain ⟨_, ⟨y, hy, rfl⟩, small⟩ :=
      exists_lt_of_csInf_lt ne (show sInf (r '' s) < 2 * sInf (r '' s) by linarith)
    let t := {x ∈ s | r x + r y ≤ dist x y}
    have out : y ∉ t := by
      intro h
      have hh := h.2
      rw [dist_self] at hh
      linarith [lower y hy]
    have fewer : ∀ F : Finset X, (∀ x ∈ F, x ∈ t) →
        (∀ x ∈ F, ∀ z ∈ F, x ≠ z → r x + r z ≤ dist x z) → F.card ≤ K := by
      intro F sub sep
      have h := pack (insert y F) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hy
        · exact (sub x hx).1) (by
          intro x hx z hz hne
          rcases Finset.mem_insert.mp hx with rfl | hxf <;>
            rcases Finset.mem_insert.mp hz with rfl | hzf
          · exact (hne rfl).elim
          · rw [add_comm, dist_comm]
            exact (sub z hzf).2
          · exact (sub x hxf).2
          · exact sep x hxf z hzf hne)
      rw [Finset.card_insert_of_notMem (fun h => out (sub y h))] at h
      exact Nat.le_of_succ_le_succ h
    obtain ⟨F, size, sub, cover⟩ := ih t (fun x h => lower x h.1) fewer
    refine ⟨insert y F, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ size), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hy
      · exact (sub x hx).1
    intro x hx
    by_cases h : r x + r y ≤ dist x y
    · obtain ⟨z, hz, close⟩ := cover x ⟨hx, h⟩
      exact ⟨z, Finset.mem_insert_of_mem hz, close⟩
    refine ⟨y, Finset.mem_insert_self _ _, ?_⟩
    have inf : sInf (r '' s) ≤ r x :=
      csInf_le ⟨δ, by rintro _ ⟨z, hz, rfl⟩; exact lower z hz⟩ ⟨x, hx, rfl⟩
    linarith

/-- Recover the inverse-square estimate in the original units. -/
theorem inverse_square {P A d : ℝ} (hp : 0 < P) (hd : 0 < d)
    (near : d ≤ 3 * (A / Real.sqrt P)) : P ≤ 9 * A ^ 2 / d ^ 2 := by
  rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hp)] at near
  rw [le_div_iff₀ (by positivity : 0 < d ^ 2)]
  calc
    P * d ^ 2 = (d * Real.sqrt P) ^ 2 := by rw [mul_pow, Real.sq_sqrt hp.le, mul_comm]
    _ ≤ (3 * A) ^ 2 := pow_le_pow_left₀ (by positivity) near 2
    _ = _ := by ring

/-- Point selection controls curvature on the inner ball and its rescaled radius.
Here the distance to the boundary is twice the retained radius at the maximizer. -/
theorem retained_radius {P Q R r a : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) (hr : 0 ≤ r)
    (ha : 0 < a) (center : P * r ^ 2 ≤ Q * (2 * a) ^ 2)
    (nearby : R * a ^ 2 ≤ Q * (2 * a) ^ 2) :
    r * Real.sqrt P / 2 ≤ a * Real.sqrt Q ∧ R ≤ 4 * Q := by
  have h := Real.sqrt_le_sqrt center
  rw [Real.sqrt_mul hp, Real.sqrt_mul hq, Real.sqrt_sq hr, Real.sqrt_sq (by positivity)] at h
  constructor
  · linarith
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
    linarith

end RicciFlow.Geometry.ALECurvature
