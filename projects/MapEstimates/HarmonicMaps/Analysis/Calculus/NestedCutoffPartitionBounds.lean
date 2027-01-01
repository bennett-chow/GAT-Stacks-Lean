/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.NestedCutoffPartition

/-!
# Uniform aggregate budgets for actual nested partition weights

Only two closed level supports can contribute at one point. The estimates
include the background term and boundary Hessians, and are independent of
the number of levels or centers.
-/
open Set ContinuousLinearMap
open scoped NNReal Topology ContDiff
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E]

private theorem sum_le_two_of_nested_support {S : ℕ → E → ℝ}
    (hS : ∀ β x, S β x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ β x, x ∈ tsupport (S (β + 1)) → S β =ᶠ[𝓝 x] (fun _ => 1))
    (n : ℕ) (x : E) (v : Fin (n + 2) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hz : ∀ i, x ∉ tsupport (nestedCutoffWeight S n i) → v i = 0)
    (hb : ∀ i, x ∈ tsupport (nestedCutoffWeight S n i) → v i ≤ B) :
    ∑ i, v i ≤ 2 * B := by
  classical
  let t := Finset.univ.filter (fun i : Fin (n + 2) => x ∈ tsupport (nestedCutoffWeight S n i))
  have hcard : t.card ≤ 2 := by
    have heq : (t : Set (Fin (n + 2))) =
        {i | x ∈ tsupport (nestedCutoffWeight S n i)} := by ext i; simp [t]
    rw [← Set.ncard_coe_finset, heq]
    exact ncard_nestedCutoffWeight_tsupport_le_two hS hnest n x
  have heq : ∑ i, v i = ∑ i ∈ t, v i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ t)
    intro i _hi hnot
    exact hz i (by simpa [t] using hnot)
  rw [heq]
  calc
    _ ≤ ∑ _i ∈ t, B := Finset.sum_le_sum fun i hi => hb i (by simpa [t] using hi)
    _ = (t.card : ℝ) * B := by simp
    _ ≤ 2 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

variable [NormedSpace ℝ E]

/-- At a working radius comparable to every contributing level, the actual
finite partition has aggregate first/second derivative bounds. Closed supports,
not merely positive weights, determine which levels contribute. -/
theorem sum_norm_fderiv_nestedCutoffPartition_bounds
    {s : ℕ → Finset ι} {φ : ℕ → ι → E → ℝ} {S : ℕ → E → ℝ}
    (hφ : ∀ β, ∀ i ∈ s β, ContDiff ℝ 2 (φ β i))
    (hφn : ∀ β, ∀ i ∈ s β, ∀ x, 0 ≤ φ β i x)
    (hsum : ∀ β x, (∑ i ∈ s β, φ β i x) = S β x)
    (hS : ∀ β x, S β x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ β x, x ∈ tsupport (S (β + 1)) → S β =ᶠ[𝓝 x] (fun _ => 1))
    {r : ℕ → ℝ} (hr : ∀ β, 0 < r β) {q : ℝ} (hq : 0 < q)
    (hstep : ∀ β, r (β + 1) = q * r β) {M₁ M₂ : ℝ≥0}
    (hbudget : ∀ β x, r β * (∑ i ∈ s β, ‖fderiv ℝ (φ β i) x‖) ≤ (M₁ : ℝ) ∧
      (r β) ^ 2 * (∑ i ∈ s β, ‖fderiv ℝ (fderiv ℝ (φ β i)) x‖) ≤ (M₂ : ℝ))
    (n : ℕ) (x : E) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hscale : ∀ i : Fin (n + 2), x ∈ tsupport (nestedCutoffWeight S n i) →
      R ≤ K * Fin.cases (r 0) (fun β : Fin (n + 1) => r β) i) :
    R * (‖fderiv ℝ (fun y => 1 - S 0 y) x‖ +
      ∑ β : Fin (n + 1), ∑ i ∈ s β, ‖fderiv ℝ (nestedCutoffPiece φ S n β i) x‖) ≤
      2 * K * (1 + q⁻¹) * (M₁ : ℝ) ∧
    R ^ 2 * (‖fderiv ℝ (fderiv ℝ (fun y => 1 - S 0 y)) x‖ +
      ∑ β : Fin (n + 1), ∑ i ∈ s β,
        ‖fderiv ℝ (fderiv ℝ (nestedCutoffPiece φ S n β i)) x‖) ≤
      2 * K ^ 2 * ((1 + q⁻¹ ^ 2) * (M₂ : ℝ) + 2 * q⁻¹ * (M₁ : ℝ) ^ 2) := by
  let B₁ : ℝ := (1 + q⁻¹) * (M₁ : ℝ)
  let B₂ : ℝ := (1 + q⁻¹ ^ 2) * (M₂ : ℝ) + 2 * q⁻¹ * (M₁ : ℝ) ^ 2
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  let D : Fin (n + 2) → ℝ := Fin.cases (‖fderiv ℝ (fun y => 1 - S 0 y) x‖)
    (fun β => ∑ i ∈ s β, ‖fderiv ℝ (nestedCutoffPiece φ S n β i) x‖)
  let H : Fin (n + 2) → ℝ := Fin.cases (‖fderiv ℝ (fderiv ℝ (fun y => 1 - S 0 y)) x‖)
    (fun β => ∑ i ∈ s β, ‖fderiv ℝ (fderiv ℝ (nestedCutoffPiece φ S n β i)) x‖)
  have hp (β : ℕ) (y : E) (hy : 0 < S (β + 1) y) : S β y = 1 :=
    (hnest β y (subset_tsupport _ hy.ne')).eq_of_nhds
  have hz (i : Fin (n + 2)) (hi : x ∉ tsupport (nestedCutoffWeight S n i)) :
      D i = 0 ∧ H i = 0 := by
    revert hi
    refine Fin.cases ?_ (fun β => ?_) i
    · intro hi
      have hzero := fderiv_of_notMem_tsupport ℝ hi
      have hzero₂ := fderiv_of_notMem_tsupport ℝ
        (fun h => hi (tsupport_fderiv_subset ℝ h))
      exact ⟨by change ‖fderiv ℝ (nestedCutoffWeight S n 0) x‖ = 0; rw [hzero, norm_zero],
        by change ‖fderiv ℝ (fderiv ℝ (nestedCutoffWeight S n 0)) x‖ = 0
           rw [hzero₂, opNorm_zero]⟩
    · intro hi
      have hnot (a : ι) (ha : a ∈ s β) : x ∉ tsupport (nestedCutoffPiece φ S n β a) :=
        fun hx => hi (tsupport_nestedCutoffPiece_subset hφn hsum hS hp n β ha hx)
      constructor
      · apply Finset.sum_eq_zero
        intro a ha
        rw [fderiv_of_notMem_tsupport ℝ (hnot a ha), norm_zero]
      · apply Finset.sum_eq_zero
        intro a ha
        rw [fderiv_of_notMem_tsupport ℝ
          (fun hx => hnot a ha (tsupport_fderiv_subset ℝ hx)), opNorm_zero]
  have hbase : r 0 * D 0 ≤ B₁ ∧ (r 0) ^ 2 * H 0 ≤ B₂ := by
    have heq : S 0 = fun y => ∑ i ∈ s 0, φ 0 i y := funext fun y => (hsum 0 y).symm
    have hD : ‖fderiv ℝ (S 0) x‖ ≤ ∑ i ∈ s 0, ‖fderiv ℝ (φ 0 i) x‖ := by
      rw [heq, fderiv_fun_sum (fun i hi => (hφ 0 i hi).differentiable (by norm_num) x)]
      exact norm_sum_le _ _
    have hH : ‖fderiv ℝ (fderiv ℝ (S 0)) x‖ ≤
        ∑ i ∈ s 0, ‖fderiv ℝ (fderiv ℝ (φ 0 i)) x‖ := by
      rw [heq]
      exact norm_fderiv_fderiv_sum_le _ _ (hφ 0) x
    have hDfun : fderiv ℝ (fun y => 1 - S 0 y) = fun y => -fderiv ℝ (S 0) y := by
      funext y
      exact fderiv_const_sub 1
    have hD0 : D 0 = ‖fderiv ℝ (S 0) x‖ := by
      change ‖fderiv ℝ (fun y => 1 - S 0 y) x‖ = _
      rw [fderiv_const_sub, norm_neg]
    have hH0 : H 0 = ‖fderiv ℝ (fderiv ℝ (S 0)) x‖ := by
      change ‖fderiv ℝ (fderiv ℝ (fun y => 1 - S 0 y)) x‖ = _
      rw [hDfun, fderiv_fun_neg]
      exact norm_neg (fderiv ℝ (fderiv ℝ (S 0)) x)
    rw [hD0, hH0]
    constructor
    · apply ((mul_le_mul_of_nonneg_left hD (hr 0).le).trans (hbudget 0 x).1).trans
      dsimp [B₁]
      nlinarith [mul_nonneg (inv_nonneg.mpr hq.le) M₁.coe_nonneg]
    · apply ((mul_le_mul_of_nonneg_left hH (sq_nonneg _)).trans (hbudget 0 x).2).trans
      dsimp [B₂]
      nlinarith [mul_nonneg (sq_nonneg q⁻¹) M₂.coe_nonneg,
        mul_nonneg (inv_nonneg.mpr hq.le) (sq_nonneg (M₁ : ℝ))]
  have hb (i : Fin (n + 2)) (hi : x ∈ tsupport (nestedCutoffWeight S n i)) :
      R * D i ≤ K * B₁ ∧ R ^ 2 * H i ≤ K ^ 2 * B₂ := by
    have hlocal :
        (Fin.cases (r 0) (fun β : Fin (n + 1) => r β) i) * D i ≤ B₁ ∧
        (Fin.cases (r 0) (fun β : Fin (n + 1) => r β) i) ^ 2 * H i ≤ B₂ := by
      refine Fin.cases hbase (fun β => ?_) i
      exact sum_norm_fderiv_nestedCutoffPiece_bounds hφ hφn hsum hS hr hq hstep
        hbudget n β x
    have hDn : 0 ≤ D i := by
      refine Fin.cases (norm_nonneg _) (fun β => ?_) i
      exact Finset.sum_nonneg fun a _ => norm_nonneg _
    have hHn : 0 ≤ H i := by
      refine Fin.cases (norm_nonneg (fderiv ℝ (fderiv ℝ (fun y => 1 - S 0 y)) x))
        (fun β => ?_) i
      exact Finset.sum_nonneg fun a _ =>
        norm_nonneg (fderiv ℝ (fderiv ℝ (nestedCutoffPiece φ S n β a)) x)
    constructor
    · calc
        _ ≤ (K * Fin.cases (r 0) (fun β : Fin (n + 1) => r β) i) * D i := by
          gcongr
          exact hscale i hi
        _ = K * (Fin.cases (r 0) (fun β : Fin (n + 1) => r β) i * D i) := by ring
        _ ≤ K * B₁ := mul_le_mul_of_nonneg_left hlocal.1 hK
    · calc
        _ ≤ (K * Fin.cases (r 0) (fun β : Fin (n + 1) => r β) i) ^ 2 * H i := by
          gcongr
          exact hscale i hi
        _ = K ^ 2 * (Fin.cases (r 0) (fun β : Fin (n + 1) => r β) i ^ 2 * H i) := by ring
        _ ≤ K ^ 2 * B₂ := mul_le_mul_of_nonneg_left hlocal.2 (sq_nonneg K)
  have hfirst := sum_le_two_of_nested_support hS hnest n x (fun i => R * D i)
    (mul_nonneg hK hB₁) (fun i hi => by rw [(hz i hi).1, mul_zero]) (fun i hi => (hb i hi).1)
  have hsecond := sum_le_two_of_nested_support hS hnest n x (fun i => R ^ 2 * H i)
    (mul_nonneg (sq_nonneg K) hB₂)
    (fun i hi => by rw [(hz i hi).2, mul_zero]) (fun i hi => (hb i hi).2)
  rw [← Finset.mul_sum, Fin.sum_univ_succ] at hfirst hsecond
  change R * (D 0 + ∑ i : Fin (n + 1), D i.succ) ≤ 2 * K * (1 + q⁻¹) * (M₁ : ℝ) ∧
    R ^ 2 * (H 0 + ∑ i : Fin (n + 1), H i.succ) ≤ 2 * K ^ 2 * B₂
  constructor
  · convert hfirst using 1
    dsimp [B₁]
    ring
  · nlinarith [hsecond]

/-- The working radius can be the actual weighted average scale. For cutoff
radii `r β` and plane-query scales `κ * r β`, no active-scale hypothesis
remains: it follows from neighborhood nesting and geometric decay. -/
theorem sum_norm_fderiv_nestedCutoffPartition_at_scale
    {s : ℕ → Finset ι} {φ : ℕ → ι → E → ℝ} {S : ℕ → E → ℝ}
    (hφ : ∀ β, ∀ i ∈ s β, ContDiff ℝ 2 (φ β i))
    (hφn : ∀ β, ∀ i ∈ s β, ∀ x, 0 ≤ φ β i x)
    (hsum : ∀ β x, (∑ i ∈ s β, φ β i x) = S β x)
    (hS : ∀ β x, S β x ∈ Icc (0 : ℝ) 1)
    (hnest : ∀ β x, x ∈ tsupport (S (β + 1)) → S β =ᶠ[𝓝 x] (fun _ => 1))
    {r : ℕ → ℝ} (hr : ∀ β, 0 < r β) {q κ : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hκ : 0 < κ) (hstep : ∀ β, r (β + 1) = q * r β) {M₁ M₂ : ℝ≥0}
    (hbudget : ∀ β x, r β * (∑ i ∈ s β, ‖fderiv ℝ (φ β i) x‖) ≤ (M₁ : ℝ) ∧
      (r β) ^ 2 * (∑ i ∈ s β, ‖fderiv ℝ (fderiv ℝ (φ β i)) x‖) ≤ (M₂ : ℝ))
    (n : ℕ) (x : E) :
    let R := nestedCutoffScale (fun β => κ / q * r β) S n x
    R * (‖fderiv ℝ (fun y => 1 - S 0 y) x‖ +
      ∑ β : Fin (n + 1), ∑ i ∈ s β, ‖fderiv ℝ (nestedCutoffPiece φ S n β i) x‖) ≤
      2 * (κ / q) * (1 + q⁻¹) * (M₁ : ℝ) ∧
    R ^ 2 * (‖fderiv ℝ (fderiv ℝ (fun y => 1 - S 0 y)) x‖ +
      ∑ β : Fin (n + 1), ∑ i ∈ s β,
        ‖fderiv ℝ (fderiv ℝ (nestedCutoffPiece φ S n β i)) x‖) ≤
      2 * (κ / q) ^ 2 * ((1 + q⁻¹ ^ 2) * (M₂ : ℝ) + 2 * q⁻¹ * (M₁ : ℝ) ^ 2) := by
  let c : ℕ → ℝ := fun β => κ / q * r β
  have hcpos (β : ℕ) : 0 < c β := mul_pos (div_pos hκ hq) (hr β)
  have hcstep (β : ℕ) : c (β + 1) = q * c β := by dsimp [c]; rw [hstep]; ring
  have hc : Antitone c := by
    apply antitone_nat_of_succ_le
    intro β
    rw [hcstep]
    exact mul_le_of_le_one_left (hcpos β).le hq₁
  have hcont (β : ℕ) : Continuous (S β) := by
    have heq : S β = fun y => ∑ i ∈ s β, φ β i y := funext fun y => (hsum β y).symm
    rw [heq]
    exact (ContDiff.sum (hφ β)).continuous
  have hbounds := nestedCutoffScale_mem_Icc (fun β => hS β x)
    (antitone_of_nested_cutoffs hS hnest x) c n
    (fun β _ => (⟨(hcpos β).le, hc (Nat.zero_le β)⟩ : c β ∈ Icc 0 (c 0)))
  apply sum_norm_fderiv_nestedCutoffPartition_bounds hφ hφn hsum hS hnest hr hq hstep
    hbudget n x hbounds.1 (div_pos hκ hq).le
  intro i
  refine Fin.cases (fun _hi => hbounds.2) (fun β hi => ?_) i
  have h := (nestedCutoffScale_mem_Icc_on_tsupport hcont hS hnest hc hq hcstep n β.succ hi).2
  have heq : c β.succ / q = κ / q * r β := by
    change (κ / q * r ((β : ℕ) + 1)) / q = _
    rw [hstep]
    field_simp [hq.ne']
  simpa only [heq, Fin.cases_succ] using h
