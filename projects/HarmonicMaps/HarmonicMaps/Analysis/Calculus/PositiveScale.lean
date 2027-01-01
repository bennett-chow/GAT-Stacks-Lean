/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.NestedCutoffScale
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Smooth positive scale sequences for Lipschitz data on a bounded domain

The original scale is used only on its domain. Actual nested cutoffs produce
smooth positive finite-stage scales, together with original centers at which
the original approximation scale is admissible. No smooth extension of the
given Lipschitz function is assumed.
-/
open Set Metric
open scoped NNReal Topology ContDiff
noncomputable section
private theorem value_le_from_nearby_center {E : Type*} [PseudoMetricSpace E]
    {D : Set E} {a : E → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L a D) {x y : E} (hx : x ∈ D) (hy : y ∈ D) {s : ℝ}
    (ha : a y ≤ s) (hd : dist x y ≤ s / 250) :
    a x ≤ (1 + (L : ℝ) / 250) * s := by
  have hdist := hL.dist_le_mul x hx y hy
  rw [Real.dist_eq] at hdist
  have hv := (le_abs_self (a x - a y)).trans hdist
  have hm := mul_le_mul_of_nonneg_left hd L.coe_nonneg
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive-scale properties hold for any actual smooth cutoffs of the
geometric sublevel sets. This keeps the chosen cutoffs visible for later
partition and projection constructions; finite-dimensionality is only needed
when constructing those cutoffs. -/
theorem nestedCutoffScale_properties_on_sublevels
    (D : Set E) (a : E → ℝ) (L : ℝ≥0) (hL : LipschitzOnWith L a D)
    (T : ℝ) (hT : 0 < T) (haT : ∀ x ∈ D, a x < T)
    (S : ℕ → E → ℝ) (M₁ : ℝ≥0)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (S i))
    (hvalue : ∀ i x, S i x ∈ Icc (0 : ℝ) 1)
    (hsupport : ∀ i, tsupport (S i) ⊆
      ⋃ y ∈ D ∩ {y | a y ≤ T * (1 / 1000 : ℝ) ^ i},
        closedBall y (4 * (T * (1 / 1000 : ℝ) ^ i / 1000)))
    (hone : ∀ i, ∀ x ∈ D, a x ≤ T * (1 / 1000 : ℝ) ^ i → S i x = 1)
    (hnest : ∀ i x, x ∈ tsupport (S (i + 1)) → S i =ᶠ[𝓝 x] (fun _ => 1))
    (hgrad : ∀ i x, (T * (1 / 1000 : ℝ) ^ i / 1000) * ‖fderiv ℝ (S i) x‖ ≤
      (M₁ : ℝ)) :
    let σ : ℕ → E → ℝ := fun n =>
      nestedCutoffScale (fun i => 1000 * (T * (1 / 1000 : ℝ) ^ i)) S n
    ∀ n,
        ContDiff ℝ ∞ (σ n) ∧
        (∀ x, σ n x ∈ Icc (T * (1 / 1000 : ℝ) ^ n) (1000 * T)) ∧
        (∀ x, ‖fderiv ℝ (σ n) x‖ ≤ (1000000 : ℝ) * (M₁ : ℝ)) ∧
        (∀ x ∈ D, a x ≤ T * (1 / 1000 : ℝ) ^ n → σ n x = T * (1 / 1000 : ℝ) ^ n) ∧
        (∀ x ∈ D, σ n x ∈ Icc
          (max (a x / (1 + (L : ℝ) / 250)) (T * (1 / 1000 : ℝ) ^ n))
          (1000 * max (a x) (T * (1 / 1000 : ℝ) ^ n))) ∧
        (∀ x, σ n x < 1000 * T → ∃ y ∈ D, a y ≤ σ n x ∧ dist x y ≤ σ n x / 250) ∧
        (∀ x, x ∉ ⋃ y ∈ D, closedBall y (T / 250) → σ n x = 1000 * T) ∧
        (∀ x, min (1000 * T) (250 * infDist x D) ≤ σ n x) ∧
        (∀ x ∈ D, (1 + (L : ℝ) / 250) * (T * (1 / 1000 : ℝ) ^ (n + 1)) < a x →
          σ (n + 1) x = σ n x) ∧
        ∀ x, σ (n + 1) x ≤ σ n x := by
  dsimp only
  let t : ℕ → ℝ := fun n => T * (1 / 1000 : ℝ) ^ n
  let r : ℕ → ℝ := fun n => t n / 1000
  let c : ℕ → ℝ := fun n => 1000 * t n
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have htstep (n : ℕ) : t (n + 1) = t n / 1000 := by dsimp [t]; rw [pow_succ]; ring
  have htmono : Antitone t := by
    apply antitone_nat_of_succ_le
    intro n
    rw [htstep]
    linarith [ht n]
  have htT (n : ℕ) : t n ≤ T := by simpa only [t, pow_zero, mul_one] using htmono (Nat.zero_le n)
  have hcnext (n : ℕ) : c (n + 1) = t n := by dsimp [c]; rw [htstep]; ring
  have hc0 : c 0 = 1000 * T := by simp only [c, t, pow_zero, mul_one]
  have hr (n : ℕ) : 0 < r n := div_pos (ht n) (by norm_num)
  have hv (i : ℕ) (x : E) := hvalue i x
  have hn (i : ℕ) (x : E) := hnest i x
  have hm (x : E) : Antitone (fun i => S i x) := antitone_of_nested_cutoffs hv hn x
  let σ : ℕ → E → ℝ := fun n => nestedCutoffScale c S n
  have hcoeff (i : ℕ) : |c (i + 1) - c i| ≤ (1000000 : ℝ) * r i := by
    rw [hcnext]
    change |t i - 1000 * t i| ≤ 1000000 * (t i / 1000)
    rw [abs_of_nonpos (by linarith [ht i])]
    linarith [ht i]
  have hb (n : ℕ) (x : E) : σ n x ∈ Icc (t n) (1000 * T) := by
    apply nestedCutoffScale_mem_Icc (fun i => hv i x) (hm x) c n
    intro i hi
    constructor
    · rw [← hcnext n]
      exact mul_le_mul_of_nonneg_left (htmono hi) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (htT i) (by norm_num)
  have hcore (i : ℕ) {x : E} (hx : x ∈ D) (hax : a x ≤ t i) : S i x = 1 :=
    hone i x hx hax
  have hcenter (n : ℕ) (x : E) (hsmall : σ n x < 1000 * T) :
      ∃ y ∈ D, a y ≤ σ n x ∧ dist x y ≤ σ n x / 250 := by
    have hs : nestedCutoffScale c S n x < c 0 := by simpa only [hc0] using hsmall
    obtain ⟨i, _hi, hSi, hci⟩ := exists_active_cutoff_le_nestedCutoffScale
      (fun i => hv i x) (hm x) c n hs
    rw [hcnext] at hci
    have hx := hsupport i (subset_tsupport _ hSi.ne')
    obtain ⟨y, hy⟩ := mem_iUnion.mp hx
    obtain ⟨hy, hxy⟩ := mem_iUnion.mp hy
    refine ⟨y, hy.1, hy.2.trans hci, ?_⟩
    have hd : dist x y ≤ 4 * r i := hxy
    dsimp [r] at hd
    linarith
  intro n
  refine ⟨contDiff_nestedCutoffScale c n (fun i => hsmooth i), hb n, ?_, ?_, ?_,
    hcenter n, ?_, ?_, ?_, ?_⟩
  · intro x
    exact norm_fderiv_nestedCutoffScale_le c r M₁ 1000000
      (fun i => (hsmooth i).differentiable (by simp)) hn hcoeff
      (fun i x => hgrad i x) n x
  · intro x hx hax
    have hone (i : ℕ) (hi : i ≤ n) : S i x = 1 := hcore i hx (hax.trans (htmono hi))
    change nestedCutoffScale c S n x = t n
    rw [nestedCutoffScale_eq_of_cutoffs_eq c S n x 1 hone]
    simp only [sub_self, mul_zero, zero_add, mul_one, hcnext]
  · intro x hx
    have hax : a x ≤ (1 + (L : ℝ) / 250) * σ n x := by
      by_cases hs : σ n x < 1000 * T
      · obtain ⟨y, hy, hay, hxy⟩ := hcenter n x hs
        exact value_le_from_nearby_center hL hx hy hay hxy
      · have heq : σ n x = 1000 * T := le_antisymm (hb n x).2 (le_of_not_gt hs)
        rw [heq]
        have hf : 1 ≤ 1 + (L : ℝ) / 250 := le_add_of_nonneg_right (by positivity)
        calc
          a x ≤ T := (haT x hx).le
          _ ≤ 1000 * T := by linarith
          _ ≤ (1 + (L : ℝ) / 250) * (1000 * T) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ 1000 * T)
    constructor
    · apply max_le _ (hb n x).1
      apply (div_le_iff₀ (by positivity : 0 < 1 + (L : ℝ) / 250)).mpr
      simpa only [mul_comm] using hax
    · have hzero : S 0 x = 1 := hcore 0 hx
        (by simpa only [t, pow_zero, mul_one] using (haT x hx).le)
      have hupper (i : Fin (n + 2)) : 0 < nestedCutoffWeight S n i x →
          c i ≤ 1000 * max (a x) (t n) := by
        refine Fin.cases ?_ (fun j => ?_) i
        · intro hi
          simp only [nestedCutoffWeight_zero, hzero, sub_self, lt_self_iff_false] at hi
        · refine Fin.lastCases ?_ (fun k => ?_) j
          · intro _hi
            change c (n + 1) ≤ _
            rw [hcnext]
            nlinarith [le_max_right (a x) (t n), ht n]
          · intro hi
            rw [nestedCutoffWeight_middle] at hi
            have hlt : t (k + 1) < a x := by
              by_contra hnot
              rw [hcore (k + 1) hx (le_of_not_gt hnot)] at hi
              linarith [(hv k x).2]
            change c (k + 1) ≤ _
            rw [hcnext]
            linarith [htstep k, le_max_left (a x) (t n)]
      exact (nestedCutoffScale_mem_Icc_of_active (fun i => hv i x) (hm x) c n
        (a := 0) (fun i hi => ⟨by dsimp [c]; positivity, hupper i hi⟩)).2
  · intro x hx
    have hzero (i : ℕ) : S i x = 0 := by
      by_contra hne
      have hmem := hsupport i (subset_tsupport _ hne)
      obtain ⟨y, hy⟩ := mem_iUnion.mp hmem
      obtain ⟨hy, hxy⟩ := mem_iUnion.mp hy
      apply hx
      refine mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy.1, ?_⟩⟩
      have hd : dist x y ≤ 4 * r i := hxy
      change dist x y ≤ T / 250
      dsimp [r] at hd
      linarith [htT i]
    change nestedCutoffScale c S n x = 1000 * T
    rw [nestedCutoffScale_eq_of_cutoffs_eq c S n x 0 (fun i _ => hzero i)]
    simp only [sub_zero, mul_one, mul_zero, add_zero, hc0]
  · intro x
    by_cases hs : σ n x < 1000 * T
    · obtain ⟨y, hy, _hay, hxy⟩ := hcenter n x hs
      apply (min_le_right _ _).trans
      have hd := (infDist_le_dist_of_mem hy).trans hxy
      linarith
    · exact (min_le_left _ _).trans (le_of_not_gt hs)
  · intro x hx hax
    have hzero : S (n + 1) x = 0 := by
      by_contra hne
      have hmem := hsupport (n + 1) (subset_tsupport _ hne)
      obtain ⟨y, hy⟩ := mem_iUnion.mp hmem
      obtain ⟨hy, hxy⟩ := mem_iUnion.mp hy
      have hd : dist x y ≤ t (n + 1) / 250 := by
        have hd' : dist x y ≤ 4 * r (n + 1) := hxy
        dsimp [r] at hd'
        linarith
      exact (not_le.mpr hax) (value_le_from_nearby_center hL hx hy.1 hy.2 hd)
    apply sub_eq_zero.mp
    change nestedCutoffScale c S (n + 1) x - nestedCutoffScale c S n x = 0
    rw [nestedCutoffScale_succ_sub, hzero, mul_zero]
  · intro x
    exact antitone_nestedCutoffScale
      (fun i j hij => mul_le_mul_of_nonneg_left (htmono hij) (by norm_num)) x
      (fun i => (hv i x).1) (Nat.le_succ n)

variable [FiniteDimensional ℝ E]

/-- A Lipschitz scale on a totally bounded domain has smooth positive
finite-stage approximations. The gradient constant depends only on the ambient
space. Comparisons retain the original Lipschitz constant and source domain;
a small smoothed scale supplies an actual admissible original center. -/
theorem exists_smooth_positive_scale_sequence :
    ∃ C : ℝ≥0, ∀ (D : Set E), TotallyBounded D → ∀ (a : E → ℝ) (L : ℝ≥0),
      LipschitzOnWith L a D → ∀ T : ℝ, 0 < T → (∀ x ∈ D, a x < T) →
      ∃ σ : ℕ → E → ℝ, ∀ n,
        ContDiff ℝ ∞ (σ n) ∧
        (∀ x, σ n x ∈ Icc (T * (1 / 1000 : ℝ) ^ n) (1000 * T)) ∧
        (∀ x, ‖fderiv ℝ (σ n) x‖ ≤ (C : ℝ)) ∧
        (∀ x ∈ D, a x ≤ T * (1 / 1000 : ℝ) ^ n → σ n x = T * (1 / 1000 : ℝ) ^ n) ∧
        (∀ x ∈ D, σ n x ∈ Icc
          (max (a x / (1 + (L : ℝ) / 250)) (T * (1 / 1000 : ℝ) ^ n))
          (1000 * max (a x) (T * (1 / 1000 : ℝ) ^ n))) ∧
        (∀ x, σ n x < 1000 * T → ∃ y ∈ D, a y ≤ σ n x ∧ dist x y ≤ σ n x / 250) ∧
        (∀ x, x ∉ ⋃ y ∈ D, closedBall y (T / 250) → σ n x = 1000 * T) ∧
        (∀ x, min (1000 * T) (250 * infDist x D) ≤ σ n x) ∧
        (∀ x ∈ D, (1 + (L : ℝ) / 250) * (T * (1 / 1000 : ℝ) ^ (n + 1)) < a x →
          σ (n + 1) x = σ n x) ∧
        ∀ x, σ (n + 1) x ≤ σ n x := by
  obtain ⟨M₁, _M₂, hcut⟩ := exists_nested_smooth_cutoffs (E := E)
  refine ⟨1000000 * M₁, ?_⟩
  intro D hD a L hL T hT haT
  let t : ℕ → ℝ := fun n => T * (1 / 1000 : ℝ) ^ n
  let r : ℕ → ℝ := fun n => t n / 1000
  let A : ℕ → Set E := fun n => D ∩ {x | a x ≤ t n}
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have htstep (n : ℕ) : t (n + 1) = t n / 1000 := by dsimp [t]; rw [pow_succ]; ring
  have hAm (n : ℕ) : A (n + 1) ⊆ A n := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change a x ≤ t n
    have hax : a x ≤ t (n + 1) := hx.2
    apply hax.trans
    rw [htstep]
    linarith [ht n]
  obtain ⟨S, hS⟩ := hcut A (fun _ => hD.subset inter_subset_left) hAm r
    (fun n => div_pos (ht n) (by norm_num)) (fun n => by dsimp [r]; rw [htstep])
  refine ⟨fun n => nestedCutoffScale (fun i => 1000 * (T * (1 / 1000 : ℝ) ^ i)) S n, ?_⟩
  have h := nestedCutoffScale_properties_on_sublevels D a L hL T hT haT S M₁
    (fun i => (hS i).1) (fun i x => (hS i).2.2.1 x)
    (fun i => (hS i).2.2.2.1)
    (fun i x hx hax => ((hS i).2.2.2.2.1 x ⟨hx, hax⟩).eq_of_nhds)
    (fun i x => (hS i).2.2.2.2.2.1 x)
    (fun i x => ((hS i).2.2.2.2.2.2 x).1)
  exact h
