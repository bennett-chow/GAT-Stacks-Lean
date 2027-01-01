/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.NestedCutoffScaleBounds

/-!
# Individual weights in a nested finite partition

The middle-level weights are the actual products of a covering cutoff with
one minus the next level's sum. The terminal level retains its covering
cutoffs. Neighborhood nesting identifies their sums with the level weights.
-/
open Set ContinuousLinearMap
open scoped NNReal Topology ContDiff
noncomputable section
variable {X ι : Type*}

/-- The nonbackground pieces of a finite nested partition. Only levels
`β ≤ n` are used; the terminal level is left unsplit. -/
def nestedCutoffPiece (φ : ℕ → ι → X → ℝ) (S : ℕ → X → ℝ)
    (n β : ℕ) (i : ι) (x : X) : ℝ :=
  if β < n then (1 - S (β + 1) x) * φ β i x else φ β i x

theorem nestedCutoffPiece_nonneg {φ : ℕ → ι → X → ℝ} {S : ℕ → X → ℝ}
    {n β : ℕ} {i : ι} {x : X} (hφ : 0 ≤ φ β i x) (hS : S (β + 1) x ≤ 1) :
    0 ≤ nestedCutoffPiece φ S n β i x := by
  unfold nestedCutoffPiece
  split_ifs
  · exact mul_nonneg (sub_nonneg.mpr hS) hφ
  · exact hφ

/-- Summing the actual pieces gives exactly the corresponding level weight. -/
theorem sum_nestedCutoffPiece {s : ℕ → Finset ι} {φ : ℕ → ι → X → ℝ}
    {S : ℕ → X → ℝ} (hsum : ∀ β x, (∑ i ∈ s β, φ β i x) = S β x)
    (hS : ∀ β x, S β x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ β x, 0 < S (β + 1) x → S β x = 1)
    (n : ℕ) (β : Fin (n + 1)) (x : X) :
    (∑ i ∈ s β, nestedCutoffPiece φ S n β i x) =
      nestedCutoffWeight S n β.succ x := by
  refine Fin.lastCases ?_ (fun j => ?_) β
  · simp only [Fin.val_last, nestedCutoffPiece, lt_self_iff_false, ite_false, hsum,
      Fin.succ_last, nestedCutoffWeight_last]
  · simp only [Fin.val_castSucc, nestedCutoffPiece, j.isLt, ite_true,
      ← Finset.mul_sum, hsum, nestedCutoffWeight_middle]
    by_cases hp : 0 < S (j + 1) x
    · rw [hnest j x hp]
      ring
    · have hz : S (j + 1) x = 0 := le_antisymm (le_of_not_gt hp) (hS (j + 1) x).1
      rw [hz]
      ring

/-- Every individual closed support lies in the closed support of its level.
Nonnegativity prevents cancellation in the sum. -/
theorem tsupport_nestedCutoffPiece_subset [TopologicalSpace X]
    {s : ℕ → Finset ι} {φ : ℕ → ι → X → ℝ} {S : ℕ → X → ℝ}
    (hφ : ∀ β, ∀ i ∈ s β, ∀ x, 0 ≤ φ β i x)
    (hsum : ∀ β x, (∑ i ∈ s β, φ β i x) = S β x)
    (hS : ∀ β x, S β x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ β x, 0 < S (β + 1) x → S β x = 1)
    (n : ℕ) (β : Fin (n + 1)) {i : ι} (hi : i ∈ s β) :
    tsupport (nestedCutoffPiece φ S n β i) ⊆ tsupport (nestedCutoffWeight S n β.succ) := by
  apply closure_mono
  intro x hx
  have hn (j : ι) (hj : j ∈ s β) : 0 ≤ nestedCutoffPiece φ S n β j x :=
    nestedCutoffPiece_nonneg (hφ β j hj x) (hS (β + 1) x).2
  have hp : 0 < nestedCutoffPiece φ S n β i x := lt_of_le_of_ne (hn i hi) (Ne.symm hx)
  have hle := Finset.single_le_sum hn hi
  rw [sum_nestedCutoffPiece hsum hS hnest] at hle
  exact (hp.trans_le hle).ne'

/-- The individual nonbackground pieces and the background form an actual
finite partition of unity on the whole space. -/
theorem sum_nestedCutoffPartition {s : ℕ → Finset ι} {φ : ℕ → ι → X → ℝ}
    {S : ℕ → X → ℝ} (hsum : ∀ β x, (∑ i ∈ s β, φ β i x) = S β x)
    (hS : ∀ β x, S β x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ β x, 0 < S (β + 1) x → S β x = 1) (n : ℕ) (x : X) :
    (1 - S 0 x) + (∑ β : Fin (n + 1), ∑ i ∈ s β, nestedCutoffPiece φ S n β i x) = 1 := by
  simp only [sum_nestedCutoffPiece hsum hS hnest]
  have h := sum_nestedCutoffWeight S n x
  rw [Fin.sum_univ_succ] at h
  exact h

/-- Splitting a cutoff does not enlarge its closed support. -/
theorem tsupport_nestedCutoffPiece_subset_original [TopologicalSpace X]
    (φ : ℕ → ι → X → ℝ) (S : ℕ → X → ℝ) (n β : ℕ) (i : ι) :
    tsupport (nestedCutoffPiece φ S n β i) ⊆ tsupport (φ β i) := by
  apply closure_mono
  intro x hx hzero
  apply hx
  simp only [nestedCutoffPiece, hzero, mul_zero, ite_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_nestedCutoffPiece {φ : ℕ → ι → E → ℝ} {S : ℕ → E → ℝ}
    {n β : ℕ} {i : ι} {k : ℕ∞} (hφ : ContDiff ℝ k (φ β i))
    (hS : ContDiff ℝ k (S (β + 1))) :
    ContDiff ℝ k (nestedCutoffPiece φ S n β i) := by
  unfold nestedCutoffPiece
  split_ifs
  · exact (contDiff_const.sub hS).mul hφ
  · exact hφ

/-- Splitting a nonnegative subpartition by `1 - g` has aggregate derivative
bounds independent of the number of its members. -/
theorem sum_norm_fderiv_one_sub_mul_bounds (s : Finset ι) (f : ι → E → ℝ)
    {g : E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (hg : ContDiff ℝ 2 g)
    (x : E) (hfn : ∀ i ∈ s, 0 ≤ f i x) (hfs : (∑ i ∈ s, f i x) ≤ 1)
    (hgv : g x ∈ Icc (0 : ℝ) 1) :
    (∑ i ∈ s, ‖fderiv ℝ (fun y => (1 - g y) * f i y) x‖) ≤
      (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) + ‖fderiv ℝ g x‖ ∧
    (∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (fun y => (1 - g y) * f i y)) x‖) ≤
      (∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (f i)) x‖) +
        2 * ‖fderiv ℝ g x‖ * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) +
        ‖fderiv ℝ (fderiv ℝ g) x‖ := by
  have h := sum_norm_fderiv_smul_bounds s f (φ := fun y => 1 - g y) (x := x)
    ((contDiff_const.sub hg).contDiffAt) (fun i hi => (hf i hi).contDiffAt)
  have hD : fderiv ℝ (fun y => 1 - g y) = fun y => -fderiv ℝ g y := by
    funext y
    exact fderiv_const_sub 1
  have hval : (∑ i ∈ s, ‖f i x‖) ≤ 1 := by
    rw [Finset.sum_congr rfl (fun i hi => Real.norm_of_nonneg (hfn i hi))]
    exact hfs
  have habs : |1 - g x| ≤ 1 := by rw [abs_of_nonneg (by linarith [hgv.2])]; linarith [hgv.1]
  simp only [smul_eq_mul, hD, fderiv_fun_neg, norm_neg] at h
  constructor
  · calc
      _ ≤ _ := h.1
      _ ≤ 1 * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) + ‖fderiv ℝ g x‖ * 1 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ _ := h.2
      _ ≤ 1 * (∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (f i)) x‖) +
          2 * ‖fderiv ℝ g x‖ * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) +
          ‖fderiv ℝ (fderiv ℝ g) x‖ * 1 := by
            gcongr
            change ‖-(fderiv ℝ (fderiv ℝ g) x)‖ ≤ _
            exact (norm_neg (fderiv ℝ (fderiv ℝ g) x)).le
      _ = _ := by ring

/-- The actual split weights have uniform scaled first/second budgets when
the parent and child cutoffs are controlled at radii `r` and `q * r`. -/
theorem sum_norm_fderiv_one_sub_mul_scaled_bounds (s : Finset ι) (f : ι → E → ℝ)
    {g : E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (hg : ContDiff ℝ 2 g)
    (x : E) (hfn : ∀ i ∈ s, 0 ≤ f i x) (hfs : (∑ i ∈ s, f i x) ≤ 1)
    (hgv : g x ∈ Icc (0 : ℝ) 1) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    {M₁ M₂ : ℝ≥0}
    (hf₁ : r * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) ≤ (M₁ : ℝ))
    (hf₂ : r ^ 2 * (∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (f i)) x‖) ≤ (M₂ : ℝ))
    (hg₁ : (q * r) * ‖fderiv ℝ g x‖ ≤ (M₁ : ℝ))
    (hg₂ : (q * r) ^ 2 * ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ (M₂ : ℝ)) :
    r * (∑ i ∈ s, ‖fderiv ℝ (fun y => (1 - g y) * f i y) x‖) ≤
      (1 + q⁻¹) * (M₁ : ℝ) ∧
    r ^ 2 * (∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (fun y => (1 - g y) * f i y)) x‖) ≤
      (1 + q⁻¹ ^ 2) * (M₂ : ℝ) + 2 * q⁻¹ * (M₁ : ℝ) ^ 2 := by
  have h := sum_norm_fderiv_one_sub_mul_bounds s f hf hg x hfn hfs hgv
  have hG₁ : r * ‖fderiv ℝ g x‖ ≤ q⁻¹ * (M₁ : ℝ) := by
    apply (le_inv_mul_iff₀ hq).mpr
    nlinarith [hg₁]
  have hG₂ : r ^ 2 * ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ q⁻¹ ^ 2 * (M₂ : ℝ) := by
    rw [inv_pow]
    apply (le_inv_mul_iff₀ (sq_pos_of_pos hq)).mpr
    nlinarith [hg₂]
  have hcross : (r * ‖fderiv ℝ g x‖) *
      (r * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖)) ≤
      (q⁻¹ * (M₁ : ℝ)) * (M₁ : ℝ) := by
    apply mul_le_mul hG₁ hf₁
    · positivity
    · positivity
  constructor
  · have hb := mul_le_mul_of_nonneg_left h.1 hr.le
    nlinarith
  · have hb := mul_le_mul_of_nonneg_left h.2 (sq_nonneg r)
    nlinarith

/-- Scaled budgets for every actual nonbackground level, including the
unsplit terminal level. The constants depend on the scale ratio, not the stage. -/
theorem sum_norm_fderiv_nestedCutoffPiece_bounds
    {s : ℕ → Finset ι} {φ : ℕ → ι → E → ℝ} {S : ℕ → E → ℝ}
    (hφ : ∀ β, ∀ i ∈ s β, ContDiff ℝ 2 (φ β i))
    (hφn : ∀ β, ∀ i ∈ s β, ∀ x, 0 ≤ φ β i x)
    (hsum : ∀ β x, (∑ i ∈ s β, φ β i x) = S β x)
    (hS : ∀ β x, S β x ∈ Icc (0 : ℝ) 1)
    {r : ℕ → ℝ} (hr : ∀ β, 0 < r β) {q : ℝ} (hq : 0 < q)
    (hstep : ∀ β, r (β + 1) = q * r β) {M₁ M₂ : ℝ≥0}
    (hbudget : ∀ β x, r β * (∑ i ∈ s β, ‖fderiv ℝ (φ β i) x‖) ≤ (M₁ : ℝ) ∧
      (r β) ^ 2 * (∑ i ∈ s β, ‖fderiv ℝ (fderiv ℝ (φ β i)) x‖) ≤ (M₂ : ℝ))
    (n β : ℕ) (x : E) :
    r β * (∑ i ∈ s β, ‖fderiv ℝ (nestedCutoffPiece φ S n β i) x‖) ≤
      (1 + q⁻¹) * (M₁ : ℝ) ∧
    (r β) ^ 2 * (∑ i ∈ s β, ‖fderiv ℝ (fderiv ℝ (nestedCutoffPiece φ S n β i)) x‖) ≤
      (1 + q⁻¹ ^ 2) * (M₂ : ℝ) + 2 * q⁻¹ * (M₁ : ℝ) ^ 2 := by
  by_cases hbn : β < n
  · have heq : S (β + 1) = fun y => ∑ i ∈ s (β + 1), φ (β + 1) i y :=
      funext fun y => (hsum (β + 1) y).symm
    have hsmooth : ContDiff ℝ 2 (S (β + 1)) := by
      rw [heq]
      exact ContDiff.sum (hφ (β + 1))
    have hD : ‖fderiv ℝ (S (β + 1)) x‖ ≤
        ∑ i ∈ s (β + 1), ‖fderiv ℝ (φ (β + 1) i) x‖ := by
      rw [heq, fderiv_fun_sum (fun i hi =>
        (hφ (β + 1) i hi).differentiable (by norm_num) x)]
      exact norm_sum_le _ _
    have hH : ‖fderiv ℝ (fderiv ℝ (S (β + 1))) x‖ ≤
        ∑ i ∈ s (β + 1), ‖fderiv ℝ (fderiv ℝ (φ (β + 1) i)) x‖ := by
      rw [heq]
      exact norm_fderiv_fderiv_sum_le _ _ (hφ (β + 1)) x
    have hchild₁ : (q * r β) * ‖fderiv ℝ (S (β + 1)) x‖ ≤ (M₁ : ℝ) := by
      rw [← hstep]
      exact (mul_le_mul_of_nonneg_left hD (hr _).le).trans (hbudget _ x).1
    have hchild₂ : (q * r β) ^ 2 * ‖fderiv ℝ (fderiv ℝ (S (β + 1))) x‖ ≤
        (M₂ : ℝ) := by
      rw [← hstep]
      exact (mul_le_mul_of_nonneg_left hH (sq_nonneg _)).trans (hbudget _ x).2
    have hfs : (∑ i ∈ s β, φ β i x) ≤ 1 := by rw [hsum]; exact (hS β x).2
    have hpiece (i : ι) : nestedCutoffPiece φ S n β i =
        fun y => (1 - S (β + 1) y) * φ β i y := by
      funext y
      exact ite_eq_left hbn
    simpa only [hpiece] using
      sum_norm_fderiv_one_sub_mul_scaled_bounds (s β) (φ β) (hφ β) hsmooth x
        (fun i hi => hφn β i hi x) hfs (hS (β + 1) x) (hr β) hq
        (hbudget β x).1 (hbudget β x).2 hchild₁ hchild₂
  · have hpiece (i : ι) : nestedCutoffPiece φ S n β i = φ β i := by
      funext y
      exact ite_eq_right hbn
    simp only [hpiece]
    constructor
    · apply (hbudget β x).1.trans
      nlinarith [mul_nonneg (inv_nonneg.mpr hq.le) M₁.coe_nonneg]
    · apply (hbudget β x).2.trans
      nlinarith [mul_nonneg (sq_nonneg q⁻¹) M₂.coe_nonneg,
        mul_nonneg (inv_nonneg.mpr hq.le) (sq_nonneg (M₁ : ℝ))]

end

noncomputable section

open Set Filter ContinuousLinearMap
open scoped NNReal Topology BigOperators

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order splitting of a nonnegative subpartition at one point. -/
theorem sum_norm_fderiv_one_sub_mul_le (s : Finset ι) (f : ι → E → ℝ)
    {g : E → ℝ} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (hg : DifferentiableAt ℝ g x)
    (hfn : ∀ i ∈ s, 0 ≤ f i x) (hfs : (∑ i ∈ s, f i x) ≤ 1)
    (hgv : g x ∈ Icc (0 : ℝ) 1) :
    (∑ i ∈ s, ‖fderiv ℝ (fun y => (1 - g y) * f i y) x‖) ≤
      (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) + ‖fderiv ℝ g x‖ := by
  have hprod := Finset.sum_le_sum fun i hi =>
    norm_fderiv_smul_le ((differentiableAt_const (1 : ℝ)).sub hg) (hf i hi)
  have hvalues : (∑ i ∈ s, ‖f i x‖) ≤ 1 := by
    rw [Finset.sum_congr rfl (fun i hi => Real.norm_of_nonneg (hfn i hi))]
    exact hfs
  have hfactor : |1 - g x| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hgv.2)]
    linarith [hgv.1]
  have hD : ‖fderiv ℝ (fun y => 1 - g y) x‖ = ‖fderiv ℝ g x‖ := by
    rw [fderiv_const_sub, norm_neg]
  change ‖fderiv ℝ ((fun _ => (1 : ℝ)) - g) x‖ = ‖fderiv ℝ g x‖ at hD
  simp only [Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hD] at hprod
  calc
    _ ≤ |1 - g x| * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) +
        ‖fderiv ℝ g x‖ * (∑ i ∈ s, ‖f i x‖) := hprod
    _ ≤ 1 * (∑ i ∈ s, ‖fderiv ℝ (f i) x‖) + ‖fderiv ℝ g x‖ * 1 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hfactor
          (Finset.sum_nonneg fun i _ => norm_nonneg (fderiv ℝ (f i) x))
      · exact mul_le_mul_of_nonneg_left hvalues (norm_nonneg _)
    _ = _ := by ring

end
