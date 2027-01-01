/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenPrefixDropHeat

/-! # The sharp `l`-coordinate Hessian bound for the ordered differential pair sum

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_R_omega_n2_omega`
(line 6575). `Prop173FloorSelectionGenPrefixDropAlgebra` bounds the factorial-normalized
length of `□ ω_l = -2 Σ_m Σ_{i<j} (…)` by `4 W_l`, using the crude pair count
`Σ_{i<j} (h_i + h_j) ≤ 2 (l - 1) Σ h`. The count is in fact exact with `l - 1`
(`sum_pair_eq_sharp_gen`): each index lies in exactly `l - 1` unordered pairs. With it the
same Hadamard and AM–GM argument gives the source constant

* `sqrt_normSq_orderedDifferentialPairSum_le_two_prefixHessianWeightGen`:
  `|□ ω_l| ≤ 2 W_l`, since `(l - 1) / (2 max (l - 2) 1) ≤ 1` for every `l ≥ 2`;
* `regularizedPrefixJacobianGen_heat_le_sharp`: `□ u_b ≤ 2 W_l` for
  `u_b = (|ω_l|² + b²)^{1/2}`;
* `abs_regularizedPrefixJacobianGen_heat_le_sharp`: `|□ u_b| ≤ 4 W_l - □ u_b`.

This is the generic-`l` form of `sqrt_normSq_orderedDifferentialPairSum_two_le_hessian`.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure

/-- The exact ordered pair count: `Σ_{i<j} (h_i + h_j) = (l - 1) Σ_i h_i`. -/
theorem sum_pair_eq_sharp_gen {l : ℕ} (h : Fin l → ℝ) :
    (∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
      (h p.1 + h p.2)) = ((l : ℝ) - 1) * ∑ i, h i := by
  rw [Finset.sum_filter, ← sum_offDiag_fst_eq_gen h]
  have hswap : (∑ p : Fin l × Fin l, if p.1 < p.2 then h p.2 else 0) =
      ∑ p : Fin l × Fin l, if p.2 < p.1 then h p.1 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  have hsplit : (∑ p : Fin l × Fin l, if p.1 < p.2 then h p.1 + h p.2 else 0) =
      (∑ p : Fin l × Fin l, if p.1 < p.2 then h p.1 else 0) +
      ∑ p : Fin l × Fin l, if p.1 < p.2 then h p.2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte, not_lt.mpr hlt.le, add_zero, ne_eq, hlt.ne,
      not_false_eq_true]
  · simp only [heq, lt_self_iff_false, ↓reduceIte, add_zero, ne_eq, not_true_eq_false]
  · simp only [not_lt.mpr hgt.le, ↓reduceIte, hgt, zero_add, ne_eq, hgt.ne',
      not_false_eq_true]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem toCMM_sum_sharp {ι : Type*} (x : M) {l : ℕ} (s : Finset ι)
    (F : ι → (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ) :
    (∑ i ∈ s, F i).toContinuousMultilinearMap = ∑ i ∈ s, (F i).toContinuousMultilinearMap := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ContinuousAlternatingMap.toContinuousMultilinearMap_zero
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    exact ContinuousAlternatingMap.toContinuousMultilinearMap_add _ _

/-- **Sharp generic-`l` pair-sum bound.** The factorial-normalized length of the actual heat
residual `-2 Σ_m Σ_{i<j} (…)` of `ω_l = df_0 ∧ … ∧ df_{l-1}` is at most twice the
`l`-th Hessian majorant. -/
theorem sqrt_normSq_orderedDifferentialPairSum_le_two_prefixHessianWeightGen
    (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ} (f : Fin l → ℝ → M → ℝ)
    (t : ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j t)) (x : M) :
    Real.sqrt (normSq0S (g t) x l
      ((-2 : ℝ) • (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
        (orderedDifferentialPairSum g f t x).toContinuousMultilinearMap) /
        (l.factorial : ℝ)) ≤
      2 * prefixHessianWeightGen (g t) (fun j => f j t) x := by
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
    rw [hPS, toCMM_sum_sharp, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [toCMM_sum_sharp, map_sum]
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
  -- it suffices to bound `‖S‖ ≤ L * W`
  suffices hmain : ‖S‖ ≤ L * prefixHessianWeightGen (g t) (fun j => f j t) x by
    have hW := prefixHessianWeightGen_nonneg (g t) (fun j => f j t) x
    rw [Real.sqrt_le_left (mul_nonneg (by norm_num) hW)]
    rw [div_le_iff₀ hfac, ← hLsq]
    have h2 : (2 * ‖S‖) ^ 2 ≤ (2 * (L * prefixHessianWeightGen (g t)
        (fun j => f j t) x)) ^ 2 :=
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
    exact mul_nonneg hL0.le hW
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
  have hcount := sum_pair_eq_sharp_gen a2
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
    _ = L * (Q * A) * (((l : ℝ) - 1) / Lm) / 2 := by
        rw [hcount]
        ring
    _ ≤ L * (Q * A) * 2 / 2 := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg hL0.le (mul_nonneg hQ hA))) (by norm_num)
        rw [div_le_iff₀ hLm]
        exact hlLm
    _ = L * prefixHessianWeightGen (g t) (fun j => f j t) x := by
        simp only [prefixHessianWeightGen, hl, ↓reduceIte, Q, A, a2, b]
        ring

/-- **Sharp pointwise heat inequality for `l` coordinates.** Under Ricci flow on `[c, d]`
with caloric coordinates `f_0, …, f_{l-1}`, the regularized `l`-prefix Jacobian satisfies
`□ u_b ≤ 2 W_l` on both closed faces, where `W_l = prefixHessianWeightGen`. -/
theorem regularizedPrefixJacobianGen_heat_le_sharp
    (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ) (c d : ℝ) (hcd : c < d)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc c d))
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (Icc c d ×ˢ (univ : Set M)))
    (hheat : ∀ i s, s ∈ Icc c d → ∀ z : M,
      HasDerivWithinAt (fun r => f i r z)
        (laplacian (LeviCivita (g s)) (g s) (f i s) z) (Icc c d) s)
    (x : M) (t : ℝ) (ht : t ∈ Icc c d) {b : ℝ} (hb : 0 < b) :
    derivWithin (fun r => regularizedPrefixJacobianGen g f b r x) (Icc c d) t -
      laplacian (LeviCivita (g t)) (g t) (regularizedPrefixJacobianGen g f b t) x ≤
      2 * prefixHessianWeightGen (g t) (fun j => f j t) x := by
  have hsmooth (j : Fin l) : ContMDiff I 𝓘(ℝ) ∞ (f j t) := by
    rw [← contMDiffOn_univ]
    exact (hf j).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩)
  have hh := regularized_orderedDifferentialTensor_heat_le_pairSum
    g f c d hcd hg hf hheat x t ht (sq_pos_of_pos hb)
  have e1 : (fun r => Real.sqrt (normSq0S (g r) x l (orderedDifferentialTensor f r x) /
      (l.factorial : ℝ) + b ^ 2)) = fun r => regularizedPrefixJacobianGen g f b r x := by
    funext r
    rw [normSq_orderedDifferentialTensor_div_factorial_eq_prefixGramDetGen]
    rfl
  have e2 : (fun z => Real.sqrt (normSq0S (g t) z l (orderedDifferentialTensor f t z) /
      (l.factorial : ℝ) + b ^ 2)) = regularizedPrefixJacobianGen g f b t := by
    funext z
    rw [normSq_orderedDifferentialTensor_div_factorial_eq_prefixGramDetGen]
    rfl
  rw [e1, e2] at hh
  exact hh.trans
    (sqrt_normSq_orderedDifferentialPairSum_le_two_prefixHessianWeightGen g f t hsmooth x)

/-- **Sharp two-sided pointwise form.** `|□ u_b| ≤ 4 W_l - □ u_b`. -/
theorem abs_regularizedPrefixJacobianGen_heat_le_sharp
    (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ) (c d : ℝ) (hcd : c < d)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc c d))
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (Icc c d ×ˢ (univ : Set M)))
    (hheat : ∀ i s, s ∈ Icc c d → ∀ z : M,
      HasDerivWithinAt (fun r => f i r z)
        (laplacian (LeviCivita (g s)) (g s) (f i s) z) (Icc c d) s)
    (x : M) (t : ℝ) (ht : t ∈ Icc c d) {b : ℝ} (hb : 0 < b) :
    |derivWithin (fun r => regularizedPrefixJacobianGen g f b r x) (Icc c d) t -
      laplacian (LeviCivita (g t)) (g t) (regularizedPrefixJacobianGen g f b t) x| ≤
      4 * prefixHessianWeightGen (g t) (fun j => f j t) x -
        (derivWithin (fun r => regularizedPrefixJacobianGen g f b r x) (Icc c d) t -
          laplacian (LeviCivita (g t)) (g t) (regularizedPrefixJacobianGen g f b t) x) := by
  have hh := regularizedPrefixJacobianGen_heat_le_sharp g f c d hcd hg hf hheat x t ht hb
  have hW := prefixHessianWeightGen_nonneg (g t) (fun j => f j t) x
  rcases le_or_gt 0 (derivWithin (fun r => regularizedPrefixJacobianGen g f b r x)
      (Icc c d) t -
      laplacian (LeviCivita (g t)) (g t) (regularizedPrefixJacobianGen g f b t) x) with hR | hR
  · rw [abs_of_nonneg hR]
    linarith only [hh]
  · rw [abs_of_neg hR]
    linarith only [hW]

end RicciFlow.Bamler.Structure
