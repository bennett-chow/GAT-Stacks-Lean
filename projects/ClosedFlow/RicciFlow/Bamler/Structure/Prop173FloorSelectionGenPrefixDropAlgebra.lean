/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.TwoCoordinateHessianHeat
import Mathlib.Analysis.MeanInequalities

/-! # The `l`-coordinate Hessian bound for the ordered differential pair sum

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_R_omega_n2_omega`
(line 6575). For caloric coordinates `f_0, …, f_{l-1}` under Ricci flow,
`□ ω_l = -2 Σ_m Σ_{i<j} (… ∧ ∇_{e_m} df_i ∧ … ∧ ∇_{e_m} df_j ∧ …)`
(`orderedDifferentialPairSum`, `ActualHeat`). This file bounds its factorial-normalized
length by four times the `l`-th Hessian majorant
`(Σ_i |∇² f_i|²)(Σ_i |∇ f_i|^{l-2})` (`prefixHessianWeightGen`), for every `l`:

* Hadamard (`normSq_orderedCotangentForm_le`) bounds each wedge by the product of its
  covector lengths;
* the product of the `l - 2` untouched gradient lengths is at most
  `(Σ_k |∇ f_k|^{l-2}) / max (l - 2) 1` (AM–GM, `prod_le_sum_pow_div_max_gen`);
* `|∇_{e_m} df_i| |∇_{e_m} df_j| ≤ (|∇_{e_m} df_i|² + |∇_{e_m} df_j|²) / 2`, the orthonormal
  row sum recovers `|∇² f_i|²` (`sum_normSq_differential_covariant_rows`), and each index
  occurs in at most `2 (l - 1)` ordered pairs (`sum_pair_le_gen`).

The result is the generic-`l` replacement of the two-coordinate
`sqrt_normSq_orderedDifferentialPairSum_two_le_hessian`.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure

/-! ## Real algebra -/

/-- AM–GM with equal weights: a product of `m ≥ 1` nonnegative numbers is at most the
mean of their `m`-th powers. -/
theorem prod_le_sum_pow_card_div_gen {ι : Type*} (T : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ T, 0 ≤ b i) (hT : T.Nonempty) :
    ∏ i ∈ T, b i ≤ (∑ i ∈ T, b i ^ T.card) / T.card := by
  have hm : T.card ≠ 0 := (Finset.card_pos.mpr hT).ne'
  have hm' : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hh := Real.geom_mean_le_arith_mean_weighted T (fun _ => ((T.card : ℝ))⁻¹)
    (fun i => b i ^ T.card) (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm'])
    (fun i hi => pow_nonneg (hb i hi) _)
  have hl : ∏ i ∈ T, (b i ^ T.card) ^ ((T.card : ℝ))⁻¹ = ∏ i ∈ T, b i :=
    Finset.prod_congr rfl fun i hi => Real.pow_rpow_inv_natCast (hb i hi) hm
  rw [hl, ← Finset.mul_sum] at hh
  rwa [div_eq_inv_mul]

/-- The product of the `l - 2` lengths left after removing two distinct indices is at most
`(Σ_k b_k^{l-2}) / max (l - 2) 1` (for `l = 2` the product is empty and the sum is `2`). -/
theorem prod_le_sum_pow_div_max_gen {l : ℕ} (hl : 2 ≤ l) (b : Fin l → ℝ)
    (hb : ∀ k, 0 ≤ b k) {i j : Fin l} (hij : i ≠ j) :
    ∏ k ∈ (Finset.univ.erase j).erase i, b k ≤
      (∑ k, b k ^ (l - 2)) / max ((l : ℝ) - 2) 1 := by
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hcard : ((Finset.univ.erase j).erase i).card = l - 2 := by
    rw [Finset.card_erase_of_mem hi, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
    omega
  rcases Nat.eq_or_lt_of_le hl with hl2 | hl3
  · subst hl2
    have hempty : (Finset.univ.erase j).erase i = ∅ :=
      Finset.card_eq_zero.mp (by rw [hcard])
    rw [hempty, Finset.prod_empty]
    norm_num
  · have hne : ((Finset.univ.erase j).erase i).Nonempty := by
      rw [← Finset.card_pos, hcard]
      omega
    have h1 := prod_le_sum_pow_card_div_gen _ b (fun k _ => hb k) hne
    rw [hcard] at h1
    have hcast : ((l - 2 : ℕ) : ℝ) = (l : ℝ) - 2 := by
      rw [Nat.cast_sub hl]
      norm_num
    have hmax : max ((l : ℝ) - 2) 1 = (l : ℝ) - 2 := by
      have : (3 : ℝ) ≤ l := by exact_mod_cast hl3
      exact max_eq_left (by linarith only [this])
    rw [hcast] at h1
    rw [hmax]
    refine h1.trans (div_le_div_of_nonneg_right ?_ ?_)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ => pow_nonneg (hb k) _
    · have : (3 : ℝ) ≤ l := by exact_mod_cast hl3
      linarith only [this]

/-- Each index occurs in at most `l - 1` of the off-diagonal ordered pairs. -/
theorem sum_offDiag_fst_eq_gen {l : ℕ} (h : Fin l → ℝ) :
    (∑ p : Fin l × Fin l, if p.1 ≠ p.2 then h p.1 else 0) = ((l : ℝ) - 1) * ∑ i, h i := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit : (∑ j : Fin l, if i ≠ j then h i else 0) =
      (∑ _j : Fin l, h i) - ∑ j : Fin l, if i = j then h i else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp [hij]
  rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- The ordered pair count: `Σ_{i<j} (h_i + h_j) ≤ 2 (l - 1) Σ_i h_i` for `h ≥ 0`. -/
theorem sum_pair_le_gen {l : ℕ} (h : Fin l → ℝ) (hh : ∀ i, 0 ≤ h i) :
    (∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
      (h p.1 + h p.2)) ≤ 2 * ((l : ℝ) - 1) * ∑ i, h i := by
  rw [Finset.sum_filter]
  have hfst := sum_offDiag_fst_eq_gen h
  have hsnd : (∑ p : Fin l × Fin l, if p.1 ≠ p.2 then h p.2 else 0) =
      ((l : ℝ) - 1) * ∑ i, h i := by
    rw [← hfst]
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, ne_comm]
  have hle : (∑ p : Fin l × Fin l, if p.1 < p.2 then h p.1 + h p.2 else 0) ≤
      (∑ p : Fin l × Fin l, if p.1 ≠ p.2 then h p.1 else 0) +
      ∑ p : Fin l × Fin l, if p.1 ≠ p.2 then h p.2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hlt : p.1 < p.2
    · simp [hlt, hlt.ne]
    · simp only [hlt, ↓reduceIte]
      split_ifs <;> linarith only [hh p.1, hh p.2]
  linarith only [hle, hfst, hsnd]

/-! ## The `l`-th Hessian majorant -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The `l`-th Hessian majorant of `l` functions at one time:
`(Σ_i |∇² f_i|²)(Σ_i |∇ f_i|^{l-2})` for `l ≥ 2`, and `0` for `l = 0, 1`. -/
def prefixHessianWeightGen (g : SmoothRiemannianMetric I M) {l : ℕ} (f : Fin l → M → ℝ)
    (x : M) : ℝ :=
  if 2 ≤ l then
    (∑ i, normSq0S g x 2 (hessTensorAt g (f i) x)) *
      (∑ i, Real.sqrt (normGradSqFun g (f i) x) ^ (l - 2))
  else 0

omit [T2Space M] [I.Boundaryless] in
theorem prefixHessianWeightGen_nonneg (g : SmoothRiemannianMetric I M) {l : ℕ}
    (f : Fin l → M → ℝ) (x : M) : 0 ≤ prefixHessianWeightGen g f x := by
  unfold prefixHessianWeightGen
  split_ifs
  · exact mul_nonneg (Finset.sum_nonneg fun i _ => normSq0S_nonneg _ _ _ _)
      (Finset.sum_nonneg fun i _ => pow_nonneg (Real.sqrt_nonneg _) _)
  · exact le_rfl

omit [T2Space M] [I.Boundaryless] in
/-- The differential and the gradient have the same squared length. -/
theorem normSq_differential_eq_normGradSq_gen (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) :
    normSq0S g x 1 (differential1FormFun (I := I) f x) = normGradSqFun g f x := by
  rw [normSq0S_eq_inner, inner0S_one_eq_cotangent, ← cotangentMetricData_inner]
  rw [(differential1FormFun_sharp_inner_apply g f f x).2.1]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem toCMM_sum_gen {ι : Type*} (x : M) {l : ℕ} (s : Finset ι)
    (F : ι → (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ) :
    (∑ i ∈ s, F i).toContinuousMultilinearMap = ∑ i ∈ s, (F i).toContinuousMultilinearMap := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ContinuousAlternatingMap.toContinuousMultilinearMap_zero
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    exact ContinuousAlternatingMap.toContinuousMultilinearMap_add _ _

/-- **Generic-`l` pair-sum bound.** The factorial-normalized length of the actual heat
residual `-2 Σ_m Σ_{i<j} (…)` of `ω_l = df_0 ∧ … ∧ df_{l-1}` is at most four times the
`l`-th Hessian majorant. -/
theorem sqrt_normSq_orderedDifferentialPairSum_le_prefixHessianWeightGen
    (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ} (f : Fin l → ℝ → M → ℝ)
    (t : ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j t)) (x : M) :
    Real.sqrt (normSq0S (g t) x l
      ((-2 : ℝ) • (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
        (orderedDifferentialPairSum g f t x).toContinuousMultilinearMap) /
        (l.factorial : ℝ)) ≤
      4 * prefixHessianWeightGen (g t) (fun j => f j t) x := by
  classical
  let F := (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2)
  let df : Fin l → Tensor0SSpace 1 I x := fun i => differential1FormFun (I := I) (f i t) x
  let row : Fin l → Fin (Module.finrank ℝ E) → Tensor0SSpace 1 I x := fun i m =>
    ((LeviCivita (g t)).multilinear 1) (fun z => differential1FormFun (I := I) (f i t) z) x
      (smoothOrthoFrame (g t) x m x)
  let α : Fin (Module.finrank ℝ E) → Fin l × Fin l → Fin l → Tensor0SSpace 1 I x :=
    fun m p => Function.update (Function.update df p.1 (row p.1 m)) p.2 (row p.2 m)
  let Wt : Fin (Module.finrank ℝ E) → Fin l × Fin l → Tensor0SSpace l I x := fun m p =>
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
      (orderedCotangentForm x l (α m p)).toContinuousMultilinearMap
  have hPS : orderedDifferentialPairSum g f t x =
      ∑ m, ∑ p ∈ F, orderedCotangentForm x l (α m p) := rfl
  have hS : (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
      (orderedDifferentialPairSum g f t x).toContinuousMultilinearMap =
      ∑ m, ∑ p ∈ F, Wt m p := by
    rw [hPS, toCMM_sum_gen, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [toCMM_sum_gen, map_sum]
  rw [hS]
  let : InnerProductSpace.Core ℝ (Tensor0SSpace l I x) :=
    (tensor0SMetricData (g t) x l).toCore
  let : NormedAddCommGroup (Tensor0SSpace l I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor0SSpace l I x) _ _ _
      (tensor0SMetricData (g t) x l).toCore
  let : InnerProductSpace ℝ (Tensor0SSpace l I x) :=
    @InnerProductSpace.ofCore ℝ (Tensor0SSpace l I x) _ _ _
      (tensor0SMetricData (g t) x l).toCore.toCore
  have hbridge (A : Tensor0SSpace l I x) : ‖A‖ ^ 2 = normSq0S (g t) x l A :=
    tensor0S_norm_sq_eq_normSq0S (g t) x A
  rw [← hbridge, norm_smul, Real.norm_eq_abs]
  norm_num only [abs_neg, abs_two]
  set S := ∑ m, ∑ p ∈ F, Wt m p with hSdef
  have hfac : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  set L := Real.sqrt (l.factorial : ℝ) with hL
  have hL0 : 0 < L := Real.sqrt_pos.mpr hfac
  have hLsq : L ^ 2 = l.factorial := Real.sq_sqrt hfac.le
  -- it suffices to bound `‖S‖ ≤ L * (2 W)`
  suffices hmain : ‖S‖ ≤ L * (2 * prefixHessianWeightGen (g t) (fun j => f j t) x) by
    have hW := prefixHessianWeightGen_nonneg (g t) (fun j => f j t) x
    rw [Real.sqrt_le_left (mul_nonneg (by norm_num) hW)]
    rw [div_le_iff₀ hfac, ← hLsq]
    have h2 : (2 * ‖S‖) ^ 2 ≤ (2 * (L * (2 * prefixHessianWeightGen (g t)
        (fun j => f j t) x))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hmain]) 2
    nlinarith only [h2]
  by_cases hl : 2 ≤ l
  swap
  · have hF : F = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun p _ hp => ?_
      have h1 := Fin.lt_def.mp hp
      have h2 := p.2.isLt
      omega
    have hS0 : S = 0 := by
      rw [hSdef, hF]
      simp only [Finset.sum_empty, Finset.sum_const_zero]
    rw [hS0, norm_zero]
    have hW := prefixHessianWeightGen_nonneg (g t) (fun j => f j t) x
    exact mul_nonneg hL0.le (mul_nonneg (by norm_num) hW)
  -- the pieces
  let c : Tensor0SSpace 1 I x → ℝ := fun β => Real.sqrt (normSq0S (g t) x 1 β)
  let b : Fin l → ℝ := fun k => Real.sqrt (normGradSqFun (g t) (f k t) x)
  let Q : ℝ := ∑ k, b k ^ (l - 2)
  let Lm : ℝ := max ((l : ℝ) - 2) 1
  let a2 : Fin l → ℝ := fun i => normSq0S (g t) x 2 (hessTensorAt (g t) (f i t) x)
  let A : ℝ := ∑ i, a2 i
  have hLm : 0 < Lm := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun k _ => pow_nonneg (Real.sqrt_nonneg _) _
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => normSq0S_nonneg _ _ _ _
  have hcdf (k : Fin l) : c (df k) = b k := by
    simp only [c, df, b, normSq_differential_eq_normGradSq_gen]
  have hrow (i : Fin l) : ∑ m, c (row i m) ^ 2 = a2 i := by
    simp only [c, Real.sq_sqrt (normSq0S_nonneg _ _ _ _)]
    exact sum_normSq_differential_covariant_rows (g t) (f i t) (hf i) x
  -- Hadamard for one term
  have hterm (m : Fin (Module.finrank ℝ E)) (p : Fin l × Fin l) (hp : p ∈ F) :
      ‖Wt m p‖ ≤ L * (Q / Lm) * (c (row p.1 m) * c (row p.2 m)) := by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := hlt.ne
    have hH := normSq_orderedCotangentForm_le (g t) x l (α m p)
    have hprod : ∏ k, c (α m p k) =
        c (row p.2 m) * (c (row p.1 m) *
          ∏ k ∈ (Finset.univ.erase p.2).erase p.1, b k) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => c (α m p k)) (Finset.mem_univ p.2),
        ← Finset.mul_prod_erase (Finset.univ.erase p.2) (fun k => c (α m p k))
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
      have e2 : α m p p.2 = row p.2 m := by simp only [α, Function.update_self]
      have e1 : α m p p.1 = row p.1 m := by
        simp only [α, Function.update_of_ne hne, Function.update_self]
      rw [e2, e1]
      congr 2
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk1 : k ≠ p.1 := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ p.2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [α, Function.update_of_ne hk2, Function.update_of_ne hk1, hcdf]
    have hcsq : ∏ k, normSq0S (g t) x 1 (α m p k) = (∏ k, c (α m p k)) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun k _ => (Real.sq_sqrt (normSq0S_nonneg _ _ _ _)).symm
    have hWsq : ‖Wt m p‖ ^ 2 ≤ (L * ∏ k, c (α m p k)) ^ 2 := by
      rw [hbridge, mul_pow, hLsq, ← hcsq]
      exact hH
    have hc0 : 0 ≤ ∏ k, c (α m p k) := Finset.prod_nonneg fun k _ => Real.sqrt_nonneg _
    have hW1 : ‖Wt m p‖ ≤ L * ∏ k, c (α m p k) :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL0.le hc0)).mp hWsq
    have hP := prod_le_sum_pow_div_max_gen hl b (fun k => Real.sqrt_nonneg _) hne
    have hr1 : 0 ≤ c (row p.1 m) := Real.sqrt_nonneg _
    have hr2 : 0 ≤ c (row p.2 m) := Real.sqrt_nonneg _
    rw [hprod] at hW1
    refine hW1.trans ?_
    have hrr := mul_nonneg hr1 hr2
    calc L * (c (row p.2 m) * (c (row p.1 m) *
          ∏ k ∈ (Finset.univ.erase p.2).erase p.1, b k))
        = L * (c (row p.1 m) * c (row p.2 m)) *
          ∏ k ∈ (Finset.univ.erase p.2).erase p.1, b k := by ring
      _ ≤ L * (c (row p.1 m) * c (row p.2 m)) * (Q / Lm) :=
          mul_le_mul_of_nonneg_left hP (mul_nonneg hL0.le hrr)
      _ = _ := by ring
  have hcount := sum_pair_le_gen a2 (fun i => normSq0S_nonneg _ _ _ _)
  have hlLm : (l : ℝ) - 1 ≤ 2 * Lm := by
    have h1 := le_max_left ((l : ℝ) - 2) 1
    have h2 := le_max_right ((l : ℝ) - 2) 1
    linarith only [h1, h2]
  have hK : 0 ≤ L * (Q / Lm) := mul_nonneg hL0.le (div_nonneg hQ hLm.le)
  calc ‖S‖ ≤ ∑ m, ∑ p ∈ F, ‖Wt m p‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
    _ ≤ ∑ m, ∑ p ∈ F, L * (Q / Lm) * ((c (row p.1 m) ^ 2 + c (row p.2 m) ^ 2) / 2) := by
        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun p hp => ?_
        refine (hterm m p hp).trans (mul_le_mul_of_nonneg_left ?_ hK)
        nlinarith only [sq_nonneg (c (row p.1 m) - c (row p.2 m))]
    _ = L * (Q / Lm) / 2 * ∑ p ∈ F, (a2 p.1 + a2 p.2) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← hrow p.1, ← hrow p.2, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ L * (Q / Lm) / 2 * (2 * ((l : ℝ) - 1) * A) :=
        mul_le_mul_of_nonneg_left hcount (div_nonneg hK (by norm_num))
    _ = L * (Q * A) * (((l : ℝ) - 1) / Lm) := by
        ring
    _ ≤ L * (Q * A) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL0.le (mul_nonneg hQ hA))
        rw [div_le_iff₀ hLm]
        exact hlLm
    _ = L * (2 * prefixHessianWeightGen (g t) (fun j => f j t) x) := by
        simp only [prefixHessianWeightGen, hl, ↓reduceIte, Q, A, a2, b]
        ring

end RicciFlow.Bamler.Structure
