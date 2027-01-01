/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Time-weighted estimates for a finite dissipative energy hierarchy

The inequalities `E'_j ≤ -c E_(j+1) + C E_j` give bounds for higher energies
at positive time in terms of the initial lowest energy alone. Polynomial time
weights retain the dissipative terms which separate Gronwall estimates discard.
Only interior right time derivatives and closed-interval continuity are required.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators

namespace DifferentialInequality

private def weight (c : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (c * t) ^ j / (j.factorial : ℝ)

private theorem weight_nonneg {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (j : ℕ) :
    0 ≤ weight c j t := by
  unfold weight
  positivity

private theorem weight_succ_hasDerivAt (c : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (weight c (j + 1)) (c * weight c j t) t := by
  have hd := (((hasDerivAt_id t).const_mul c).pow (j + 1)).div_const
    ((j + 1).factorial : ℝ)
  convert hd using 1
  · funext r
    rfl
  · simp only [weight, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    rfl

private def weightedEnergy (c : ℝ) (m : ℕ) (E : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), weight c j t * E j t

private theorem weightedEnergy_deriv_bound {c C t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (m : ℕ) {E E' : ℕ → ℝ → ℝ}
    (hderiv : ∀ j ≤ m, HasDerivWithinAt (E j) (E' j t) (Ici t) t)
    (hdiss : ∀ j ≤ m, E' j t ≤ -c * E (j + 1) t + C * E j t) :
    ∃ D : ℝ, HasDerivWithinAt (weightedEnergy c m E) D (Ici t) t ∧
      D ≤ C * weightedEnergy c m E t - c * weight c m t * E (m + 1) t := by
  induction m with
  | zero =>
      refine ⟨E' 0 t, ?_, ?_⟩
      · convert hderiv 0 le_rfl using 1
        funext r
        simp [weightedEnergy, weight]
      · simpa [weightedEnergy, weight, sub_eq_add_neg, add_comm, mul_comm] using
          hdiss 0 le_rfl
  | succ m ih =>
      obtain ⟨D, hD, hDb⟩ := ih
        (fun j hj => hderiv j (by omega)) (fun j hj => hdiss j (by omega))
      have hw := (weight_succ_hasDerivAt c m t).hasDerivWithinAt (s := Ici t)
      have he := hderiv (m + 1) le_rfl
      have hsum := hD.add (hw.mul he)
      have hsplit : weightedEnergy c (m + 1) E = fun r =>
          weightedEnergy c m E r + weight c (m + 1) r * E (m + 1) r := by
        funext r
        simp only [weightedEnergy, Finset.sum_range_succ]
      refine ⟨D + (c * weight c m t * E (m + 1) t +
        weight c (m + 1) t * E' (m + 1) t), ?_, ?_⟩
      · rw [hsplit]
        exact hsum
      · have hb := mul_le_mul_of_nonneg_left (hdiss (m + 1) le_rfl)
          (weight_nonneg hc ht (m + 1))
        rw [hsplit]
        dsimp only
        nlinarith

/-- Polynomial time weights bound a finite nonnegative dissipative energy
hierarchy by its initial lowest energy. The real growth constant may have either
sign; only right derivatives strictly between the endpoints are assumed. -/
theorem energy_hierarchy_weighted_sum_le {T c C : ℝ} (m : ℕ) (hc : 0 ≤ c)
    {E E' : ℕ → ℝ → ℝ}
    (hcont : ∀ j ≤ m, ContinuousOn (E j) (Icc 0 T))
    (hnonneg : ∀ j ≤ m + 1, ∀ t ∈ Icc 0 T, 0 ≤ E j t)
    (hderiv : ∀ j ≤ m, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (E j) (E' j t) (Ici t) t)
    (hdiss : ∀ j ≤ m, ∀ t ∈ Ioo 0 T,
      E' j t ≤ -c * E (j + 1) t + C * E j t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑ j ∈ Finset.range (m + 1), (c * t) ^ j / (j.factorial : ℝ) * E j t) ≤
      Real.exp (C * t) * E 0 0 := by
  let F := weightedEnergy c m E
  have hFcont : ContinuousOn F (Icc 0 T) := by
    apply continuousOn_finsetSum
    intro j hj
    have hjm : j ≤ m := by simpa using hj
    exact (by unfold weight; fun_prop : ContinuousOn (weight c j) (Icc 0 T)).mul
      (hcont j hjm)
  have hFzero : F 0 = E 0 0 := by
    simp [F, weightedEnergy, weight, Finset.sum_range_succ']
  have hFderiv (r : ℝ) (hr : r ∈ Ioo 0 T) :
      ∃ D : ℝ, HasDerivWithinAt F D (Ici r) r ∧ D ≤ C * F r := by
    obtain ⟨D, hD, hb⟩ := weightedEnergy_deriv_bound hc hr.1.le m
      (fun j hj => hderiv j hj r hr) (fun j hj => hdiss j hj r hr)
    refine ⟨D, hD, hb.trans ?_⟩
    have : 0 ≤ c * weight c m r * E (m + 1) r :=
      mul_nonneg (mul_nonneg hc (weight_nonneg hc hr.1.le m))
        (hnonneg (m + 1) le_rfl r (Ioo_subset_Icc_self hr))
    exact sub_le_self _ this
  let G : ℝ → ℝ := fun r => Real.exp (-C * r) * F r
  have hGcont : ContinuousOn G (Icc 0 T) :=
    (by fun_prop : ContinuousOn (fun r => Real.exp (-C * r)) (Icc 0 T)).mul hFcont
  have hGderiv (r : ℝ) (hr : r ∈ Ioo 0 T) :
      ∃ D : ℝ, HasDerivWithinAt G D (Ici r) r ∧ D ≤ 0 := by
    obtain ⟨D, hD, hb⟩ := hFderiv r hr
    have he := (((hasDerivAt_id r).const_mul (-C)).exp).hasDerivWithinAt.fun_mul hD
    refine ⟨Real.exp (-C * r) * -C * F r + Real.exp (-C * r) * D, ?_, ?_⟩
    · simpa [G] using he
    nlinarith [mul_le_mul_of_nonneg_left hb (Real.exp_pos (-C * r)).le]
  have hGle : G t ≤ G 0 := by
    by_cases ht0 : t = 0
    · exact ht0 ▸ le_rfl
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hε (ε : ℝ) (hε : ε ∈ Ioo 0 t) : G t ≤ G ε := by
      apply image_le_of_liminf_slope_right_le_deriv_boundary
        (hGcont.mono (Icc_subset_Icc hε.1.le ht.2))
        (B := fun _ => G ε) (B' := fun _ => 0) le_rfl continuousOn_const
        (fun x _ => hasDerivWithinAt_const x (Ici x) (G ε)) ?_ ⟨hε.2.le, le_rfl⟩
      intro r hr d hd
      obtain ⟨D, hD, hb⟩ := hGderiv r ⟨hε.1.trans_le hr.1, hr.2.trans_le ht.2⟩
      exact hD.liminf_right_slope_le (hb.trans_lt hd)
    exact ContinuousWithinAt.closure_le
      (by rw [closure_Ioo htpos.ne]; exact ⟨le_rfl, htpos.le⟩)
      continuousWithinAt_const
      ((hGcont 0 ⟨le_rfl, ht.1.trans ht.2⟩).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))) hε
  have hbound : F t ≤ Real.exp (C * t) * E 0 0 := by
    have hmul := mul_le_mul_of_nonneg_left hGle (Real.exp_pos (C * t)).le
    simpa [G, hFzero, ← mul_assoc, ← Real.exp_add] using hmul
  exact hbound

/-- At positive time, the highest energy of a finite dissipative hierarchy is
bounded using only the initial lowest energy. No bound on any higher initial
energy is assumed. Constants describe the supplied fixed time interval. -/
theorem energy_hierarchy_smoothing_bound {T c C : ℝ} (m : ℕ) (hc : 0 < c)
    {E E' : ℕ → ℝ → ℝ}
    (hcont : ∀ j ≤ m, ContinuousOn (E j) (Icc 0 T))
    (hnonneg : ∀ j ≤ m + 1, ∀ t ∈ Icc 0 T, 0 ≤ E j t)
    (hderiv : ∀ j ≤ m, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (E j) (E' j t) (Ici t) t)
    (hdiss : ∀ j ≤ m, ∀ t ∈ Ioo 0 T,
      E' j t ≤ -c * E (j + 1) t + C * E j t)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    E m t ≤ (m.factorial : ℝ) / (c * t) ^ m * Real.exp (C * t) * E 0 0 := by
  have hsum := energy_hierarchy_weighted_sum_le m hc.le hcont hnonneg hderiv hdiss
    (t := t) ⟨ht.le, htT⟩
  have hterm : (c * t) ^ m / (m.factorial : ℝ) * E m t ≤
      ∑ j ∈ Finset.range (m + 1), (c * t) ^ j / (j.factorial : ℝ) * E j t := by
    apply Finset.single_le_sum (f := fun j : ℕ =>
      (c * t) ^ j / (j.factorial : ℝ) * E j t) (a := m)
    · intro j hj
      apply mul_nonneg
      · positivity
      · exact hnonneg j (by simpa using (Finset.mem_range.mp hj).le) t ⟨ht.le, htT⟩
    · simp
  have hpos : 0 < (c * t) ^ m / (m.factorial : ℝ) := by positivity
  have h : E m t ≤ (Real.exp (C * t) * E 0 0) /
      ((c * t) ^ m / (m.factorial : ℝ)) := by
    apply (le_div_iff₀ hpos).mpr
    simpa only [mul_comm] using hterm.trans hsum
  convert h using 1
  field_simp

end DifferentialInequality
