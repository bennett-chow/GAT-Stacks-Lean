import Continuation.SignatureSmoothContractible.Barycentric
import Mathlib.Tactic

/-! The affine prism coordinates, their faces, domain and smoothness. -/

noncomputable section
open scoped ContDiff
namespace IndexTheory.DeRham

/-- Merge the barycentric coordinates `i` and `i + 1`. -/
def mergeCoord {n : ℕ} (i : Fin (n + 1)) (t : Fin (n + 2) → ℝ) : Fin (n + 1) → ℝ :=
  fun l => (if (l : ℕ) ≤ i then t l.castSucc else 0) + (if (i : ℕ) ≤ l then t l.succ else 0)

theorem mergeCoord_insertNth_succ {n : ℕ} (i : Fin (n + 1)) (t : Fin (n + 1) → ℝ) :
    mergeCoord i (Fin.insertNth i.succ 0 t) = t := by
  funext l
  simp only [mergeCoord, insertNth_apply_eq, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> try omega
  all_goals simp

theorem mergeCoord_insertNth_castSucc {n : ℕ} (i : Fin (n + 1)) (t : Fin (n + 1) → ℝ) :
    mergeCoord i (Fin.insertNth i.castSucc 0 t) = t := by
  funext l
  simp only [mergeCoord, insertNth_apply_eq, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> try omega
  all_goals simp

theorem mergeCoord_insertNth_low {m : ℕ} {j : Fin (m + 1)} {q : Fin (m + 2)}
    (h : q ≤ j.castSucc) (t : Fin (m + 2) → ℝ) :
    mergeCoord j.succ (Fin.insertNth q.castSucc 0 t) = Fin.insertNth q 0 (mergeCoord j t) := by
  have hq := Fin.le_def.1 h
  rw [Fin.val_castSucc] at hq
  funext l
  simp only [mergeCoord, insertNth_apply_eq, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> try omega
  all_goals first
    | (solve | simp)
    | (simp only [add_tsub_cancel_right, Fin.eta, Fin.castSucc_mk, Fin.succ_mk, add_right_inj,
        zero_add]; exact congrArg t (Fin.ext (Nat.sub_add_cancel (by omega)).symm))

theorem mergeCoord_insertNth_high {m : ℕ} {j : Fin (m + 1)} {q : Fin (m + 2)}
    (h : j.castSucc < q) (t : Fin (m + 2) → ℝ) :
    mergeCoord j.castSucc (Fin.insertNth q.succ 0 t) = Fin.insertNth q 0 (mergeCoord j t) := by
  have hq := Fin.lt_def.1 h
  rw [Fin.val_castSucc] at hq
  funext l
  simp only [mergeCoord, insertNth_apply_eq, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> try omega
  all_goals first
    | (solve | simp)
    | (simp only [add_tsub_cancel_right, Fin.eta, Fin.succ_mk, zero_add]
       exact congrArg t (Fin.ext (Nat.sub_add_cancel (by omega)).symm))

theorem baryCoord_tail {k : ℕ} (v : Fin (k + 1) → ℝ) (h : ∑ l, v l = 1) :
    baryCoord (Fin.tail v) = v := by
  conv_rhs => rw [← Fin.cons_self_tail v]
  rw [baryCoord]
  congr 1
  have ht : ∑ m : Fin k, Fin.tail v m = ∑ m : Fin k, v m.succ := rfl
  rw [Fin.sum_univ_succ] at h
  rw [ht]
  linarith

theorem sum_mergeCoord {n : ℕ} (i : Fin (n + 1)) (t : Fin (n + 2) → ℝ) :
    ∑ l, mergeCoord i t l = ∑ l, t l := by
  have hsplit : ∀ l : Fin (n + 2),
      t l = (if (l : ℕ) ≤ i then t l else 0) + (if (i : ℕ) < l then t l else 0) := by
    intro l
    by_cases h : (l : ℕ) ≤ i
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h, ite_eq_left (by omega), zero_add]
  have hi := i.isLt
  have hA : ∑ l : Fin (n + 2), (if (l : ℕ) ≤ i then t l else 0) =
      ∑ l : Fin (n + 1), (if (l : ℕ) ≤ i then t l.castSucc else 0) := by
    rw [Fin.sum_univ_castSucc, ite_eq_right (by simp only [Fin.val_last]; omega), add_zero]
    simp only [Fin.val_castSucc]
  have hB : ∑ l : Fin (n + 2), (if (i : ℕ) < l then t l else 0) =
      ∑ l : Fin (n + 1), (if (i : ℕ) ≤ l then t l.succ else 0) := by
    rw [Fin.sum_univ_succ, ite_eq_right (by simp), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine if_congr ?_ rfl rfl
    rw [Fin.val_succ]
    omega
  rw [Finset.sum_congr rfl fun l _ => hsplit l, Finset.sum_add_distrib, hA, hB,
    ← Finset.sum_add_distrib]
  rfl

/-- The sum of the barycentric coordinates beyond position `i`. -/
def upperSum {n : ℕ} (i : Fin (n + 1)) (t : Fin (n + 2) → ℝ) : ℝ :=
  ∑ l : Fin (n + 2), if (i : ℕ) < (l : ℕ) then t l else 0

theorem upperSum_insertNth {n : ℕ} (i : Fin (n + 2)) (p : Fin (n + 3)) (t : Fin (n + 2) → ℝ) :
    upperSum i (Fin.insertNth p 0 t) =
      ∑ l : Fin (n + 2), if (i : ℕ) < (p.succAbove l : ℕ) then t l else 0 := by
  rw [upperSum, Fin.sum_univ_succAbove _ p, Fin.insertNth_apply_same, ite_self, zero_add]
  simp only [Fin.insertNth_apply_succAbove]

theorem upperSum_insertNth_low {m : ℕ} {j : Fin (m + 1)} {q : Fin (m + 2)}
    (h : q ≤ j.castSucc) (t : Fin (m + 2) → ℝ) :
    upperSum j.succ (Fin.insertNth q.castSucc 0 t) = upperSum j t := by
  have hq := Fin.le_def.1 h
  rw [Fin.val_castSucc] at hq
  rw [upperSum_insertNth, upperSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine if_congr ?_ rfl rfl
  rw [val_succAbove, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> constructor <;> intro <;> omega

theorem upperSum_insertNth_high {m : ℕ} {j : Fin (m + 1)} {q : Fin (m + 2)}
    (h : j.castSucc < q) (t : Fin (m + 2) → ℝ) :
    upperSum j.castSucc (Fin.insertNth q.succ 0 t) = upperSum j t := by
  have hq := Fin.lt_def.1 h
  rw [Fin.val_castSucc] at hq
  rw [upperSum_insertNth, upperSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine if_congr ?_ rfl rfl
  rw [val_succAbove, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> constructor <;> intro <;> omega

theorem upperSum_insertNth_diag {n : ℕ} (j : Fin n) (t : Fin (n + 1) → ℝ) :
    upperSum j.castSucc (Fin.insertNth j.castSucc.succ 0 t) =
      upperSum j.succ (Fin.insertNth j.succ.castSucc 0 t) := by
  unfold upperSum
  rw [Fin.sum_univ_succAbove _ j.castSucc.succ,
    Fin.sum_univ_succAbove _ j.succ.castSucc, Fin.insertNth_apply_same, Fin.insertNth_apply_same,
    ite_self, ite_self]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  refine if_congr ?_ rfl rfl
  rw [← Fin.succ_castSucc, val_succAbove, Fin.val_succ, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> constructor <;> intro <;> omega

theorem upperSum_zero_insertNth_zero {n : ℕ} (t : Fin (n + 1) → ℝ) :
    upperSum (0 : Fin (n + 1)) (Fin.insertNth 0 0 t) = ∑ l, t l := by
  rw [upperSum, Fin.sum_univ_succ, Fin.insertNth_apply_same, ite_self, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ite_eq_left (by simp), ← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]

theorem upperSum_last_insertNth_last {n : ℕ} (t : Fin (n + 1) → ℝ) :
    upperSum (Fin.last n) (Fin.insertNth (Fin.last (n + 1)) 0 t) = 0 := by
  unfold upperSum
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (l : ℕ) = n + 1
  · have : l = Fin.last (n + 1) := Fin.ext hl
    rw [this, Fin.insertNth_apply_same, ite_self]
  · have := l.isLt
    exact ite_eq_right (by simp only [Fin.val_last]; omega)

/-- The time coordinate of the `i`-th simplex of the prism `ℝ × Δ^n`. -/
def prismTime {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  upperSum i (baryCoord x)

/-- The space coordinate of the `i`-th simplex of the prism `ℝ × Δ^n`. -/
def prismSpace {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  Fin.tail (mergeCoord i (baryCoord x))

theorem baryCoord_prismSpace {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    baryCoord (prismSpace i x) = mergeCoord i (baryCoord x) :=
  baryCoord_tail _ (by rw [sum_mergeCoord, sum_baryCoord])

theorem prismTime_faceMap_low {m : ℕ} {j : Fin (m + 1)} {q : Fin (m + 2)}
    (h : q ≤ j.castSucc) (y : Fin (m + 1) → ℝ) :
    prismTime j.succ (faceMap q.castSucc y) = prismTime j y := by
  rw [prismTime, baryCoord_faceMap, upperSum_insertNth_low h, prismTime]

theorem prismSpace_faceMap_low {m : ℕ} {j : Fin (m + 1)} {q : Fin (m + 2)}
    (h : q ≤ j.castSucc) (y : Fin (m + 1) → ℝ) :
    prismSpace j.succ (faceMap q.castSucc y) = faceMap q (prismSpace j y) := by
  apply baryCoord_injective
  rw [baryCoord_prismSpace, baryCoord_faceMap, mergeCoord_insertNth_low h, baryCoord_faceMap,
    baryCoord_prismSpace]

theorem prismTime_faceMap_high {m : ℕ} {j : Fin (m + 1)} {q : Fin (m + 2)}
    (h : j.castSucc < q) (y : Fin (m + 1) → ℝ) :
    prismTime j.castSucc (faceMap q.succ y) = prismTime j y := by
  rw [prismTime, baryCoord_faceMap, upperSum_insertNth_high h, prismTime]

theorem prismSpace_faceMap_high {m : ℕ} {j : Fin (m + 1)} {q : Fin (m + 2)}
    (h : j.castSucc < q) (y : Fin (m + 1) → ℝ) :
    prismSpace j.castSucc (faceMap q.succ y) = faceMap q (prismSpace j y) := by
  apply baryCoord_injective
  rw [baryCoord_prismSpace, baryCoord_faceMap, mergeCoord_insertNth_high h, baryCoord_faceMap,
    baryCoord_prismSpace]

theorem prismTime_faceMap_diag {n : ℕ} (j : Fin n) (y : Fin n → ℝ) :
    prismTime j.castSucc (faceMap j.castSucc.succ y) =
      prismTime j.succ (faceMap j.succ.castSucc y) := by
  rw [prismTime, prismTime, baryCoord_faceMap, baryCoord_faceMap, upperSum_insertNth_diag]

theorem prismSpace_faceMap_diag {n : ℕ} (j : Fin n) (y : Fin n → ℝ) :
    prismSpace j.castSucc (faceMap j.castSucc.succ y) =
      prismSpace j.succ (faceMap j.succ.castSucc y) := by
  apply baryCoord_injective
  rw [baryCoord_prismSpace, baryCoord_prismSpace, baryCoord_faceMap, baryCoord_faceMap,
    mergeCoord_insertNth_succ, mergeCoord_insertNth_castSucc]

theorem prismTime_zero_faceMap_zero {n : ℕ} (y : Fin n → ℝ) :
    prismTime (0 : Fin (n + 1)) (faceMap 0 y) = 1 := by
  rw [prismTime, baryCoord_faceMap, upperSum_zero_insertNth_zero, sum_baryCoord]

theorem prismSpace_zero_faceMap_zero {n : ℕ} (y : Fin n → ℝ) :
    prismSpace (0 : Fin (n + 1)) (faceMap 0 y) = y := by
  apply baryCoord_injective
  have h := mergeCoord_insertNth_castSucc (0 : Fin (n + 1)) (baryCoord y)
  rw [Fin.castSucc_zero] at h
  rw [baryCoord_prismSpace, baryCoord_faceMap, h]

theorem prismTime_last_faceMap_last {n : ℕ} (y : Fin n → ℝ) :
    prismTime (Fin.last n) (faceMap (Fin.last (n + 1)) y) = 0 := by
  rw [prismTime, baryCoord_faceMap, upperSum_last_insertNth_last]

theorem prismSpace_last_faceMap_last {n : ℕ} (y : Fin n → ℝ) :
    prismSpace (Fin.last n) (faceMap (Fin.last (n + 1)) y) = y := by
  apply baryCoord_injective
  rw [baryCoord_prismSpace, baryCoord_faceMap, ← Fin.succ_last, mergeCoord_insertNth_succ]

private theorem mem_stdSimplexAff_iff_baryCoord' {k : ℕ} (y : Fin k → ℝ) :
    y ∈ stdSimplexAff k ↔ ∀ l, 0 ≤ baryCoord y l := by
  rw [Fin.forall_fin_succ]
  simp only [baryCoord, Fin.cons_zero, Fin.cons_succ, sub_nonneg]
  change ((∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1) ↔ _
  exact and_comm

/-- The prism maps send the standard simplex into `[0, 1] × Δ^n`: the time coordinate. -/
theorem prismTime_mem_Icc {n : ℕ} (i : Fin (n + 1)) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ stdSimplexAff (n + 1)) : prismTime i x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_stdSimplexAff_iff_baryCoord'] at hx
  unfold prismTime upperSum
  refine ⟨Finset.sum_nonneg fun l _ => ?_, (Finset.sum_le_sum fun l _ => ?_).trans
    (sum_baryCoord x).le⟩
  · split_ifs
    exacts [hx l, le_rfl]
  · split_ifs
    exacts [le_rfl, hx l]

/-- The prism maps send the standard simplex into `[0, 1] × Δ^n`: the space coordinate. -/
theorem prismSpace_mem_stdSimplexAff {n : ℕ} (i : Fin (n + 1)) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ stdSimplexAff (n + 1)) : prismSpace i x ∈ stdSimplexAff n := by
  rw [mem_stdSimplexAff_iff_baryCoord'] at hx
  rw [mem_stdSimplexAff_iff_baryCoord', baryCoord_prismSpace]
  intro l
  unfold mergeCoord
  refine add_nonneg ?_ ?_
  · split_ifs
    exacts [hx _, le_rfl]
  · split_ifs
    exacts [hx _, le_rfl]

/-! ### Smoothness of the prism maps -/

private theorem contDiff_ite_apply {k : ℕ} (c : Prop) [Decidable c] (a : Fin k) :
    ContDiff ℝ ∞ (fun t : Fin k → ℝ => if c then t a else 0) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact contDiff_apply ℝ (fun _ => ℝ) a
  · simp only [hc, ↓reduceIte]
    exact contDiff_const

private theorem contDiff_baryCoord' {k : ℕ} : ContDiff ℝ ∞ (baryCoord (k := k)) := by
  refine contDiff_pi.2 fun l => ?_
  cases l using Fin.cases with
  | zero =>
    simp only [baryCoord, Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum fun m _ => contDiff_apply ℝ (fun _ => ℝ) m)
  | succ m =>
    simp only [baryCoord, Fin.cons_succ]
    exact contDiff_apply ℝ (fun _ => ℝ) m

theorem contDiff_upperSum {n : ℕ} (i : Fin (n + 1)) : ContDiff ℝ ∞ (upperSum i) :=
  ContDiff.sum fun l _ => contDiff_ite_apply _ l

theorem contDiff_mergeCoord {n : ℕ} (i : Fin (n + 1)) : ContDiff ℝ ∞ (mergeCoord i) :=
  contDiff_pi.2 fun l => (contDiff_ite_apply _ l.castSucc).add (contDiff_ite_apply _ l.succ)

theorem contDiff_prismTime {n : ℕ} (i : Fin (n + 1)) : ContDiff ℝ ∞ (prismTime i) :=
  (contDiff_upperSum i).comp contDiff_baryCoord'

theorem contDiff_prismSpace {n : ℕ} (i : Fin (n + 1)) : ContDiff ℝ ∞ (prismSpace i) :=
  contDiff_pi.2 fun m =>
    (contDiff_apply ℝ (fun _ => ℝ) m.succ).comp ((contDiff_mergeCoord i).comp contDiff_baryCoord')

end IndexTheory.DeRham
