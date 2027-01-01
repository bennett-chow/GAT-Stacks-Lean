/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.NestedCutoffs
import HarmonicMaps.Algebra.Order.BigOperators.PositiveWeights
import Mathlib.Algebra.BigOperators.Fin

/-! # Shared nested-cutoff derivatives and local fixed-scale budgets

Source: Chow--Jiang--Naber, working revision V200, Chapter6,
c:reifenberg:intrinsic_nested_cutoffs and c:reifenberg:intrinsic_nested_scale_local.
The same nested physical family and finite partition are retained. Query radius,
graph scale and active physical scale remain distinct.
-/

open Set ContinuousLinearMap
open scoped NNReal Topology ContDiff
noncomputable section
variable {X : Type*}

/-- The finite weighted scale associated to nested cutoffs. `c 0` is the
background value; `c (i+1)` is the scale associated to the cutoff `S i`. -/
def nestedCutoffScale (c : ℕ → ℝ) (S : ℕ → X → ℝ) (n : ℕ) (x : X) : ℝ :=
  c 0 * (1 - S 0 x) + (∑ i ∈ Finset.range n, c (i + 1) * (S i x - S (i + 1) x)) +
    c (n + 1) * S n x

/-- Discrete summation by parts for the finite weighted scale. -/
theorem nestedCutoffScale_eq_sum (c : ℕ → ℝ) (S : ℕ → X → ℝ) (n : ℕ) (x : X) :
    nestedCutoffScale c S n x = c 0 +
      ∑ i ∈ Finset.range (n + 1), (c (i + 1) - c i) * S i x := by
  induction n with
  | zero => simp [nestedCutoffScale]; ring
  | succ n ih =>
    simp only [nestedCutoffScale, Finset.sum_range_succ] at ih ⊢
    linarith

/-- Adding a level changes the scale only on that level's cutoff. -/
theorem nestedCutoffScale_succ_sub (c : ℕ → ℝ) (S : ℕ → X → ℝ) (n : ℕ) (x : X) :
    nestedCutoffScale c S (n + 1) x - nestedCutoffScale c S n x =
      (c (n + 2) - c (n + 1)) * S (n + 1) x := by
  rw [nestedCutoffScale_eq_sum, nestedCutoffScale_eq_sum, Finset.sum_range_succ]
  ring

/-- Decreasing scale values and nonnegative cutoffs make the finite smoothed
scales decrease with the stage. Nesting is not needed for this conclusion. -/
theorem antitone_nestedCutoffScale {c : ℕ → ℝ} {S : ℕ → X → ℝ}
    (hc : Antitone c) (x : X) (hS : ∀ i, 0 ≤ S i x) :
    Antitone (fun n => nestedCutoffScale c S n x) := by
  apply antitone_nat_of_succ_le
  intro n
  apply sub_nonpos.mp
  rw [nestedCutoffScale_succ_sub]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc (Nat.le_succ _))) (hS _)

/-- When the finite cutoff list has one common value, only the two endpoint
scales contribute. In particular this gives the exact core and exterior values. -/
theorem nestedCutoffScale_eq_of_cutoffs_eq (c : ℕ → ℝ) (S : ℕ → X → ℝ)
    (n : ℕ) (x : X) (a : ℝ) (hS : ∀ i ≤ n, S i x = a) :
    nestedCutoffScale c S n x = c 0 * (1 - a) + c (n + 1) * a := by
  unfold nestedCutoffScale
  rw [hS 0 (Nat.zero_le _), hS n le_rfl]
  have hz : ∑ i ∈ Finset.range n, c (i + 1) * (S i x - S (i + 1) x) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    rw [hS i hin.le, hS (i + 1) (Nat.succ_le_of_lt hin), sub_self, mul_zero]
  rw [hz, add_zero]

/-- The unweighted background, difference, and terminal pieces sum to one. -/
theorem sum_nested_cutoff_weights (S : ℕ → X → ℝ) (n : ℕ) (x : X) :
    (1 - S 0 x) + (∑ i ∈ Finset.range n, (S i x - S (i + 1) x)) + S n x = 1 := by
  have h := nestedCutoffScale_eq_sum (fun _ => 1) S n x
  simpa only [nestedCutoffScale, one_mul, sub_self, zero_mul, Finset.sum_const_zero,
    add_zero] using h

/-- The explicit finite partition weights: background, successive differences,
and the final cutoff. -/
def nestedCutoffWeight (S : ℕ → X → ℝ) (n : ℕ) (i : Fin (n + 2)) (x : X) : ℝ :=
  Fin.cases (1 - S 0 x)
    (Fin.lastCases (S n x) (fun j : Fin n => S j x - S (j + 1) x)) i

@[simp] theorem nestedCutoffWeight_zero (S : ℕ → X → ℝ) (n : ℕ) (x : X) :
    nestedCutoffWeight S n 0 x = 1 - S 0 x := rfl

@[simp] theorem nestedCutoffWeight_last (S : ℕ → X → ℝ) (n : ℕ) (x : X) :
    nestedCutoffWeight S n (Fin.last (n + 1)) x = S n x := by
  change nestedCutoffWeight S n (Fin.last n).succ x = S n x
  simp only [nestedCutoffWeight, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem nestedCutoffWeight_middle (S : ℕ → X → ℝ) (n : ℕ) (i : Fin n) (x : X) :
    nestedCutoffWeight S n i.castSucc.succ x = S i x - S (i + 1) x := by
  simp only [nestedCutoffWeight, Fin.cases_succ, Fin.lastCases_castSucc]

/-- The finite scale is the actual weighted average with these weights. -/
theorem nestedCutoffScale_eq_weighted_sum (c : ℕ → ℝ) (S : ℕ → X → ℝ)
    (n : ℕ) (x : X) : nestedCutoffScale c S n x =
      ∑ i : Fin (n + 2), c i * nestedCutoffWeight S n i x := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [nestedCutoffWeight, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_castSucc,
    Fin.lastCases_last, Fin.val_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc]
  rw [Fin.sum_univ_eq_sum_range (fun j => c (j + 1) * (S j x - S (j + 1) x)) n]
  unfold nestedCutoffScale
  ring

/-- The finite cutoff weights have total mass one. -/
theorem sum_nestedCutoffWeight (S : ℕ → X → ℝ) (n : ℕ) (x : X) :
    ∑ i : Fin (n + 2), nestedCutoffWeight S n i x = 1 := by
  have h := nestedCutoffScale_eq_weighted_sum (fun _ => 1) S n x
  rw [nestedCutoffScale_eq_sum] at h
  simpa only [sub_self, zero_mul, Finset.sum_const_zero, add_zero, one_mul] using h.symm

/-- Nonincreasing cutoffs in [0,1] give nonnegative finite partition weights. -/
theorem nestedCutoffWeight_nonneg {S : ℕ → X → ℝ} {x : X}
    (hS : ∀ i, S i x ∈ Icc (0 : ℝ) 1) (hmono : Antitone (fun i => S i x))
    (n : ℕ) (i : Fin (n + 2)) : 0 ≤ nestedCutoffWeight S n i x := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact sub_nonneg.mpr (hS 0).2
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.succ_last, nestedCutoffWeight_last] using (hS n).1
    · simpa only [nestedCutoffWeight_middle] using sub_nonneg.mpr (hmono (Nat.le_succ j))

/-- Refining the last level preserves every earlier partition weight. -/
theorem nestedCutoffWeight_stable (S : ℕ → X → ℝ) (n : ℕ) (i : Fin (n + 1)) (x : X) :
    nestedCutoffWeight S (n + 1) i.castSucc.castSucc x =
      nestedCutoffWeight S n i.castSucc x := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change nestedCutoffWeight S (n + 1) j.castSucc.castSucc.succ x =
      nestedCutoffWeight S n j.castSucc.succ x
    rw [nestedCutoffWeight_middle, nestedCutoffWeight_middle]
    rfl

/-- The previous final weight splits into one difference weight and the new
final weight, preserving its total mass exactly. -/
theorem nestedCutoffWeight_refine_last (S : ℕ → X → ℝ) (n : ℕ) (x : X) :
    nestedCutoffWeight S n (Fin.last n).succ x =
      nestedCutoffWeight S (n + 1) (Fin.last n).succ.castSucc x +
        nestedCutoffWeight S (n + 1) (Fin.last (n + 1)).succ x := by
  change nestedCutoffWeight S n (Fin.last n).succ x =
    nestedCutoffWeight S (n + 1) (Fin.last n).castSucc.succ x +
      nestedCutoffWeight S (n + 1) (Fin.last (n + 1)).succ x
  simp only [Fin.succ_last, nestedCutoffWeight_last, nestedCutoffWeight_middle, Fin.val_last]
  ring

/-- Only the scale values with positive weight matter for bounds on the average. -/
theorem nestedCutoffScale_mem_Icc_of_active {S : ℕ → X → ℝ} {x : X}
    (hS : ∀ i, S i x ∈ Icc (0 : ℝ) 1) (hmono : Antitone (fun i => S i x))
    (c : ℕ → ℝ) (n : ℕ) {a b : ℝ}
    (hc : ∀ i : Fin (n + 2), 0 < nestedCutoffWeight S n i x → c i ∈ Icc a b) :
    nestedCutoffScale c S n x ∈ Icc a b := by
  rw [nestedCutoffScale_eq_weighted_sum]
  have hn (i : Fin (n + 2)) : 0 ≤ nestedCutoffWeight S n i x :=
    nestedCutoffWeight_nonneg hS hmono n i
  have hi (i : Fin (n + 2)) :
      a * nestedCutoffWeight S n i x ≤ c i * nestedCutoffWeight S n i x ∧
      c i * nestedCutoffWeight S n i x ≤ b * nestedCutoffWeight S n i x := by
    rcases (hn i).eq_or_lt with hz | hp
    · simp only [← hz, mul_zero, le_refl, and_self]
    · exact ⟨mul_le_mul_of_nonneg_right (hc i hp).1 (hn i),
        mul_le_mul_of_nonneg_right (hc i hp).2 (hn i)⟩
  constructor
  · calc
      a = ∑ i : Fin (n + 2), a * nestedCutoffWeight S n i x := by
        rw [← Finset.mul_sum, sum_nestedCutoffWeight, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hi i).1
  · calc
      _ ≤ ∑ i : Fin (n + 2), b * nestedCutoffWeight S n i x :=
        Finset.sum_le_sum fun i _ => (hi i).2
      _ = b := by rw [← Finset.mul_sum, sum_nestedCutoffWeight, mul_one]

/-- Bounds for every value in the finite scale list also bound their average. -/
theorem nestedCutoffScale_mem_Icc {S : ℕ → X → ℝ} {x : X}
    (hS : ∀ i, S i x ∈ Icc (0 : ℝ) 1) (hmono : Antitone (fun i => S i x))
    (c : ℕ → ℝ) (n : ℕ) {a b : ℝ} (hc : ∀ i ≤ n + 1, c i ∈ Icc a b) :
    nestedCutoffScale c S n x ∈ Icc a b :=
  nestedCutoffScale_mem_Icc_of_active hS hmono c n (fun i _ => hc i (by omega))

/-- Below the background value, a finite nested scale has an active cutoff
whose own scale is no larger than the weighted scale. -/
theorem exists_active_cutoff_le_nestedCutoffScale {S : ℕ → X → ℝ} {x : X}
    (hS : ∀ i, S i x ∈ Icc (0 : ℝ) 1) (hmono : Antitone (fun i => S i x))
    (c : ℕ → ℝ) (n : ℕ) (hb : nestedCutoffScale c S n x < c 0) :
    ∃ i ≤ n, 0 < S i x ∧ c (i + 1) ≤ nestedCutoffScale c S n x := by
  have havg := nestedCutoffScale_eq_weighted_sum c S n x
  obtain ⟨i, _hi, hwi, hci⟩ := Finset.exists_pos_weight_le_sum Finset.univ
    (fun i : Fin (n + 2) => nestedCutoffWeight S n i x) (fun i => c i)
    (fun i _ => nestedCutoffWeight_nonneg hS hmono n i) (sum_nestedCutoffWeight S n x)
  simp only [mul_comm] at hci
  rw [← havg] at hci
  have hne : i ≠ 0 := by
    intro heq
    subst i
    exact (not_le.mpr hb) hci
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne
  refine Fin.lastCases ?_ (fun k => ?_) j hwi hci
  · intro hw hc
    exact ⟨n, le_rfl, by simpa only [Fin.succ_last, nestedCutoffWeight_last] using hw, hc⟩
  · intro hw hc
    refine ⟨k, (Fin.is_lt k).le, ?_, hc⟩
    rw [nestedCutoffWeight_middle] at hw
    linarith [(hS (k + 1)).1]

section Topological
variable [TopologicalSpace X] {S : ℕ → X → ℝ}

/-- Neighborhood nesting makes the cutoffs pointwise nonincreasing. -/
theorem antitone_of_nested_cutoffs
    (hS : ∀ n x, S n x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ n x, x ∈ tsupport (S (n + 1)) → S n =ᶠ[𝓝 x] (fun _ => 1))
    (x : X) : Antitone (fun n => S n x) := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases hz : S (n + 1) x = 0
  · rw [hz]
    exact (hS n x).1
  · have hp : S n x = 1 :=
      (hnest n x (subset_tsupport _ hz)).eq_of_nhds
    rw [hp]
    exact (hS (n + 1) x).2

end Topological

section Pullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X]

private theorem nested_scale_pullback_derivatives_pairwise
    {S : ℕ → X → ℝ} (F : E → X) {x : E} (hF : ContinuousAt F x)
    (hnest : ∀ i y, y ∈ tsupport (S (i + 1)) → S i =ᶠ[𝓝 y] (fun _ => 1)) :
    Pairwise (fun i j =>
      fderiv ℝ (fun y => S i (F y)) x = 0 ∨
        fderiv ℝ (fun y => S j (F y)) x = 0) := by
  have hsupports : Antitone (fun i => tsupport (S i)) := by
    apply antitone_nat_of_succ_le
    intro i y hy
    apply subset_tsupport
    have heq : S i y = 1 := (hnest i y hy).eq_of_nhds
    exact heq.trans_ne one_ne_zero
  have hzero {i j : ℕ} (hij : i < j)
      (hj : fderiv ℝ (fun y => S j (F y)) x ≠ 0) :
      fderiv ℝ (fun y => S i (F y)) x = 0 := by
    have hx : F x ∈ tsupport (S j) := by
      by_contra hx
      have hgerm := hF.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)
      change (fun y : E => S j (F y)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) at hgerm
      exact hj (by rw [hgerm.fderiv_eq, fderiv_const_apply])
    have hi : F x ∈ tsupport (S (i + 1)) :=
      hsupports (Nat.succ_le_of_lt hij) hx
    have hgerm := hF.eventually (hnest i (F x) hi)
    change (fun y : E => S i (F y)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) at hgerm
    rw [hgerm.fderiv_eq, fderiv_const_apply]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · by_cases hj : fderiv ℝ (fun y => S j (F y)) x = 0
    · exact Or.inr hj
    · exact Or.inl (hzero hlt hj)
  · by_cases hi : fderiv ℝ (fun y => S i (F y)) x = 0
    · exact Or.inl hi
    · exact Or.inr (hzero hgt hi)

omit [TopologicalSpace X] in
/-- Differentiate the literal pulled-back scale by its finite summation formula. -/
theorem hasFDerivAt_nestedCutoffScale_comp
    {S : ℕ → X → ℝ} (c : ℕ → ℝ) (F : E → X) {x : E}
    (hS : ∀ i, DifferentiableAt ℝ (fun y => S i (F y)) x) (n : ℕ) :
    HasFDerivAt (fun y => nestedCutoffScale c S n (F y))
      (∑ i ∈ Finset.range (n + 1),
        (c (i + 1) - c i) • fderiv ℝ (fun y => S i (F y)) x) x := by
  have hformula : (fun y => nestedCutoffScale c S n (F y)) =
      fun y => c 0 + ∑ i ∈ Finset.range (n + 1),
        (c (i + 1) - c i) • S i (F y) := by
    funext y
    exact nestedCutoffScale_eq_sum c S n (F y)
  rw [hformula]
  exact (HasFDerivAt.fun_sum (fun i _ =>
    (hS i).hasFDerivAt.const_smul (c (i + 1) - c i))).const_add (c 0)

/-- Physical neighborhood nesting prevents accumulation in the derivative of
the actual pulled-back finite scale. Only continuity of the pullback at the
query and first derivatives of the pulled-back cutoffs there are required. -/
theorem norm_fderiv_nestedCutoffScale_comp_le
    {S : ℕ → X → ℝ} (c r : ℕ → ℝ) (M K : ℝ≥0)
    (F : E → X) {x : E} (hF : ContinuousAt F x)
    (hS : ∀ i, DifferentiableAt ℝ (fun y => S i (F y)) x)
    (hnest : ∀ i y, y ∈ tsupport (S (i + 1)) → S i =ᶠ[𝓝 y] (fun _ => 1))
    (hc : ∀ i, |c (i + 1) - c i| ≤ (K : ℝ) * r i)
    (hder : ∀ i, r i * ‖fderiv ℝ (fun y => S i (F y)) x‖ ≤ (M : ℝ))
    (n : ℕ) :
    ‖fderiv ℝ (fun y => nestedCutoffScale c S n (F y)) x‖ ≤
      (K : ℝ) * (M : ℝ) := by
  classical
  rw [(hasFDerivAt_nestedCutoffScale_comp c F hS n).fderiv]
  by_cases hex : ∃ i ∈ Finset.range (n + 1),
      fderiv ℝ (fun y => S i (F y)) x ≠ 0
  · obtain ⟨i, hi, hdi⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => by
      rw [(nested_scale_pullback_derivatives_pairwise F hF hnest hji).resolve_right hdi,
        smul_zero])]
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ((K : ℝ) * r i) * ‖fderiv ℝ (fun y => S i (F y)) x‖ :=
        mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
      _ = (K : ℝ) * (r i * ‖fderiv ℝ (fun y => S i (F y)) x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hder i) K.coe_nonneg
  · have hz : (∑ i ∈ Finset.range (n + 1),
        (c (i + 1) - c i) • fderiv ℝ (fun y => S i (F y)) x) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [not_ne_iff.mp (fun hdi => hex ⟨i, hi, hdi⟩), smul_zero]
    rw [hz, norm_zero]
    positivity

end Pullback

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : ℕ → E → ℝ}

/-- Taking a finite weighted scale preserves the given differentiability order. -/
theorem contDiff_nestedCutoffScale {k : ℕ∞} (c : ℕ → ℝ) (n : ℕ)
    (hS : ∀ i, ContDiff ℝ k (S i)) : ContDiff ℝ k (nestedCutoffScale c S n) := by
  exact ((contDiff_const.mul (contDiff_const.sub (hS 0))).add
    (ContDiff.sum fun i _ => contDiff_const.mul ((hS i).sub (hS (i + 1))))).add
    (contDiff_const.mul (hS n))

/-- The derivative bound is independent of the number of levels. The input
budgets are the individual cutoff bounds and coefficient/scale ratios; the
absence of accumulation follows from neighborhood nesting. -/
theorem norm_fderiv_nestedCutoffScale_le (c r : ℕ → ℝ) (M K : ℝ≥0)
    (hS : ∀ i, Differentiable ℝ (S i))
    (hnest : ∀ n y, y ∈ tsupport (S (n + 1)) → S n =ᶠ[𝓝 y] (fun _ => 1))
    (hc : ∀ i, |c (i + 1) - c i| ≤ (K : ℝ) * r i)
    (hder : ∀ i x, r i * ‖fderiv ℝ (S i) x‖ ≤ (M : ℝ)) (n : ℕ) (x : E) :
    ‖fderiv ℝ (nestedCutoffScale c S n) x‖ ≤ (K : ℝ) * (M : ℝ) := by
  exact norm_fderiv_nestedCutoffScale_comp_le c r M K id continuousAt_id
    (fun i => hS i x) hnest hc (fun i => hder i x) n

end Calculus
end
