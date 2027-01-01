import IndexTheory.DeRham.SmoothSingularCochains
import IndexTheory.DeRham.Barycentric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Homotopy invariance of smooth singular cohomology

* `smoothPullback f hf k`: pullback of smooth singular cochains along a smooth map
  (`(f^# c) σ = c (σ.pushforward f hf)`), commuting
  with the coboundary and functorial; `smoothCohomologyMap f hf k` is the induced map on
  smooth singular cohomology.
* The prism over the standard simplex: `prismTime i` and `prismSpace i` are the two components of
  the affine map `ρᵢ : ℝ^{n+1} → ℝ × ℝ^n` onto the simplex `[v₀, …, vᵢ, wᵢ, …, wₙ]` of the
  prism `[0, 1] × Δ^n`, where `vⱼ = (0, vertex j)` and `wⱼ = (1, vertex j)`. In barycentric
  coordinates `t` of `ℝ^{n+1}`, the time is `∑_{l > i} t_l` and the space point has barycentric
  coordinates `t` with `tᵢ` and `t_{i+1}` merged (`mergeCoord`).
* `prismOperator hF n`: for a smooth homotopy `F : ℝ × M → N`,
  `(P c) σ = ∑ᵢ (-1)^i c (F ∘ (id × σ) ∘ ρᵢ)`, and the chain homotopy identities
  `P δ = F₁^# - F₀^#` in degree `0` and `δ P + P δ = F₁^# - F₀^#` in positive degrees
  (Hatcher, Theorem 2.10).
* Homotopy invariance `smoothCohomologyMap_eq_of_homotopy`.
* A smoothly contractible manifold has the smooth singular cohomology of a point; in
  particular so does a star-shaped open subset of a real normed space
  (`subsingleton_smoothSingularCohomology_of_starConvex`,
  `smoothSingularCohomologyZeroEquivOfStarConvex`).

Smooth simplices are maps on `Δ^k` with a smooth extension to an open neighbourhood (Lee).
The prism pieces send `Δ^{n+1}` into `[0, 1] × Δ^n` (`prismTime_mem_Icc`,
`prismSpace_mem_stdSimplexAff`), and the extension of `F ∘ (id × σ) ∘ ρᵢ` uses the extension
of `σ`. Homotopies `F : ℝ × M → N` are smooth on all of `ℝ × M`; for a star-shaped set the
straight-line contraction is reparametrised in time by `Real.smoothTransition`, which keeps it
inside the set for all times.
-/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

private theorem neg_one_pow_mul_self (a : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ a * ((-1 : ℝ) ^ a * x) = x := by
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- The combinatorics of the prism operator. -/
theorem prism_double_sum {n : ℕ} (F : Fin (n + 1) → Fin (n + 2) → ℝ)
    (G : Fin n → Fin (n + 1) → ℝ)
    (hlow : ∀ (j : Fin n) (q : Fin (n + 1)), q ≤ j.castSucc → F j.succ q.castSucc = G j q)
    (hhigh : ∀ (j : Fin n) (q : Fin (n + 1)), j.castSucc < q → F j.castSucc q.succ = G j q)
    (hdiag : ∀ j : Fin n, F j.castSucc j.castSucc.succ = F j.succ j.succ.castSucc) :
    ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * ∑ p : Fin (n + 2), (-1 : ℝ) ^ (p : ℕ) * F i p +
      ∑ p : Fin (n + 1), (-1 : ℝ) ^ (p : ℕ) * ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * G j p =
    F 0 0 - F (Fin.last n) (Fin.last (n + 1)) := by
  set a : Fin (n + 1) → Fin (n + 2) → ℝ :=
    fun i p => (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (p : ℕ) * F i p) with ha
  set b : Fin n → Fin (n + 1) → ℝ :=
    fun j q => (-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (q : ℕ) * G j q) with hb
  -- split each term according to the position of `p` relative to `i`
  have hsplit : ∀ (i : Fin (n + 1)) (p : Fin (n + 2)), a i p =
      ((if (p : ℕ) < i then a i p else 0) + (if (p : ℕ) = i then F i p else 0)) +
        ((if (p : ℕ) = i + 1 then -F i p else 0) + (if (i : ℕ) + 1 < p then a i p else 0)) := by
    intro i p
    rcases lt_trichotomy (p : ℕ) i with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      ring
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega),
        ite_eq_right (by omega), ha]
      dsimp only
      rw [h, neg_one_pow_mul_self]
      ring
    · rcases Nat.lt_or_ge (i + 1 : ℕ) p with h' | h'
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left h']
        ring
      · have hp : (p : ℕ) = i + 1 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp,
          ite_eq_right (by omega), ha]
        dsimp only
        rw [hp, pow_succ, mul_neg_one, neg_mul, mul_neg, neg_one_pow_mul_self]
        ring
  have hL : ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * ∑ p : Fin (n + 2), (-1 : ℝ) ^ (p : ℕ) * F i p
      = ∑ i, ∑ p, a i p := by
    simp only [ha, Finset.mul_sum]
  have h1 : ∑ i : Fin (n + 1), ∑ p : Fin (n + 2), (if (p : ℕ) < i then a i p else 0) =
      -∑ j : Fin n, ∑ q : Fin (n + 1), (if (q : ℕ) ≤ j then b j q else 0) := by
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun p _ => ite_eq_right (by simp)), zero_add,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    rw [Fin.sum_univ_castSucc, ite_eq_right (by simp only [Fin.val_last, Fin.val_succ]; omega),
      add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (q : ℕ) ≤ j
    · rw [ite_eq_left (by simp only [Fin.val_castSucc, Fin.val_succ]; omega), ite_eq_left hq,
        ha, hb]
      dsimp only
      rw [hlow j q (Fin.le_def.2 (by rw [Fin.val_castSucc]; exact hq)), Fin.val_succ,
        Fin.val_castSucc, pow_succ]
      ring
    · rw [ite_eq_right (by simp only [Fin.val_castSucc, Fin.val_succ]; omega), ite_eq_right hq,
        neg_zero]
  have h4 : ∑ i : Fin (n + 1), ∑ p : Fin (n + 2), (if (i : ℕ) + 1 < p then a i p else 0) =
      -∑ j : Fin n, ∑ q : Fin (n + 1), (if (j : ℕ) < q then b j q else 0) := by
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun p _ => ite_eq_right (by
      have := p.isLt
      simp only [Fin.val_last]
      omega)), add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_succ, ite_eq_right (by simp), zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (j : ℕ) < q
    · rw [ite_eq_left (by simp only [Fin.val_castSucc, Fin.val_succ]; omega), ite_eq_left hq,
        ha, hb]
      dsimp only
      rw [hhigh j q (Fin.lt_def.2 (by rw [Fin.val_castSucc]; exact hq)), Fin.val_succ,
        Fin.val_castSucc, pow_succ]
      ring
    · rw [ite_eq_right (by simp only [Fin.val_castSucc, Fin.val_succ]; omega), ite_eq_right hq,
        neg_zero]
  have h2 : ∑ i : Fin (n + 1), ∑ p : Fin (n + 2), (if (p : ℕ) = i then F i p else 0) =
      ∑ i : Fin (n + 1), F i i.castSucc := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single i.castSucc (fun p hp => ite_eq_right (fun h => hp (Fin.ext
      (by rw [h, Fin.val_castSucc]))))]
    exact ite_eq_left (Fin.val_castSucc i)
  have h3 : ∑ i : Fin (n + 1), ∑ p : Fin (n + 2), (if (p : ℕ) = i + 1 then -F i p else 0) =
      -∑ i : Fin (n + 1), F i i.succ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single i.succ (fun p hp => ite_eq_right (fun h => hp (Fin.ext
      (by rw [h, Fin.val_succ]))))]
    exact ite_eq_left (Fin.val_succ i)
  have hG : ∑ p : Fin (n + 1), (-1 : ℝ) ^ (p : ℕ) * ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * G j p =
      ∑ j : Fin n, ∑ q : Fin (n + 1), (if (q : ℕ) ≤ j then b j q else 0) +
        ∑ j : Fin n, ∑ q : Fin (n + 1), (if (j : ℕ) < q then b j q else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (q : ℕ) ≤ j
    · rw [ite_eq_left hq, ite_eq_right (by omega), add_zero, hb]
      ring
    · rw [ite_eq_right hq, ite_eq_left (by omega), zero_add, hb]
      ring
  have e1 : ∑ i : Fin (n + 1), F i i.castSucc =
      F 0 0 + ∑ j : Fin n, F j.succ j.succ.castSucc := by
    rw [Fin.sum_univ_succ, Fin.castSucc_zero]
  have e2 : ∑ i : Fin (n + 1), F i i.succ =
      ∑ j : Fin n, F j.succ j.succ.castSucc + F (Fin.last n) (Fin.last (n + 1)) := by
    rw [Fin.sum_univ_castSucc, Fin.succ_last]
    simp only [hdiag]
  rw [hL, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => hsplit i p]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, h3, h4, hG, e1, e2]
  ring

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
  all_goals simp
  all_goals exact congrArg t (Fin.ext (Nat.sub_add_cancel (by omega)).symm)

theorem mergeCoord_insertNth_high {m : ℕ} {j : Fin (m + 1)} {q : Fin (m + 2)}
    (h : j.castSucc < q) (t : Fin (m + 2) → ℝ) :
    mergeCoord j.castSucc (Fin.insertNth q.succ 0 t) = Fin.insertNth q 0 (mergeCoord j t) := by
  have hq := Fin.lt_def.1 h
  rw [Fin.val_castSucc] at hq
  funext l
  simp only [mergeCoord, insertNth_apply_eq, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> try omega
  all_goals simp
  all_goals exact congrArg t (Fin.ext (Nat.sub_add_cancel (by omega)).symm)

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
  show ((∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1) ↔ _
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
    exact contDiff_apply ℝ ℝ a
  · simp only [hc, ↓reduceIte]
    exact contDiff_const

private theorem contDiff_baryCoord' {k : ℕ} : ContDiff ℝ ∞ (baryCoord (k := k)) := by
  refine contDiff_pi.2 fun l => ?_
  cases l using Fin.cases with
  | zero =>
    simp only [baryCoord, Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum fun m _ => contDiff_apply ℝ ℝ m)
  | succ m =>
    simp only [baryCoord, Fin.cons_succ]
    exact contDiff_apply ℝ ℝ m

theorem contDiff_upperSum {n : ℕ} (i : Fin (n + 1)) : ContDiff ℝ ∞ (upperSum i) :=
  ContDiff.sum fun l _ => contDiff_ite_apply _ l

theorem contDiff_mergeCoord {n : ℕ} (i : Fin (n + 1)) : ContDiff ℝ ∞ (mergeCoord i) :=
  contDiff_pi.2 fun l => (contDiff_ite_apply _ l.castSucc).add (contDiff_ite_apply _ l.succ)

theorem contDiff_prismTime {n : ℕ} (i : Fin (n + 1)) : ContDiff ℝ ∞ (prismTime i) :=
  (contDiff_upperSum i).comp contDiff_baryCoord'

theorem contDiff_prismSpace {n : ℕ} (i : Fin (n + 1)) : ContDiff ℝ ∞ (prismSpace i) :=
  contDiff_pi.2 fun m =>
    (contDiff_apply ℝ ℝ m.succ).comp ((contDiff_mergeCoord i).comp contDiff_baryCoord')

/-! ### Pullback of smooth singular cochains -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- The pullback of smooth singular cochains along a smooth map, `(f^# c) σ = c (f ∘ σ)`. -/
def smoothPullback (f : M → N) (hf : ContMDiff I I' ∞ f) (k : ℕ) :
    SmoothCochain I' N k →ₗ[ℝ] SmoothCochain I M k where
  toFun c σ := c (σ.pushforward f hf)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smoothPullback_apply (f : M → N) (hf : ContMDiff I I' ∞ f) (k : ℕ)
    (c : SmoothCochain I' N k) (σ : SmoothSimplex I M k) :
    smoothPullback f hf k c σ = c (σ.pushforward f hf) :=
  rfl

/-- The pullback commutes with the coboundary. -/
theorem smoothCoboundary_smoothPullback (f : M → N) (hf : ContMDiff I I' ∞ f) (k : ℕ)
    (c : SmoothCochain I' N k) :
    smoothCoboundary k (smoothPullback f hf k c) =
      smoothPullback f hf (k + 1) (smoothCoboundary k c) :=
  rfl

theorem smoothPullback_comp (g : N → P) (hg : ContMDiff I' I'' ∞ g) (f : M → N)
    (hf : ContMDiff I I' ∞ f) (k : ℕ) :
    smoothPullback (g ∘ f) (hg.comp hf) k = smoothPullback f hf k ∘ₗ smoothPullback g hg k :=
  rfl

theorem smoothPullback_id (k : ℕ) :
    smoothPullback (id : M → M) (contMDiff_id : ContMDiff I I ∞ id) k = LinearMap.id :=
  rfl

/-! ### The prism operator -/

theorem contMDiff_slice {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F) (s : ℝ) :
    ContMDiff I I' ∞ (fun x => F (s, x)) :=
  hF.comp (contMDiff_const.prodMk contMDiff_id)

/-- The `i`-th simplex of the prism over `σ`, pushed forward along the homotopy `F`:
`F ∘ (id × σ) ∘ ρᵢ`, where `ρᵢ` is the affine simplex `[v₀, …, vᵢ, wᵢ, …, wₙ]` of
`[0, 1] × Δ^n` (`vⱼ = (0, vertex j)`, `wⱼ = (1, vertex j)`). Its smooth extension is
`F ∘ (id × σ') ∘ ρᵢ` on the preimage under `ρᵢ` of the domain of the extension `σ'` of `σ`. -/
def prismSimplex {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F) {n : ℕ}
    (σ : SmoothSimplex I M n) (i : Fin (n + 1)) : SmoothSimplex I' N (n + 1) :=
  ⟨fun x => F (prismTime i x, σ.1 ⟨prismSpace i x, prismSpace_mem_stdSimplexAff i x.2⟩),
    fun x => F (prismTime i x, σ.extension (prismSpace i x)),
    prismSpace i ⁻¹' σ.extensionDomain,
    σ.isOpen_extensionDomain.preimage (contDiff_prismSpace i).continuous,
    fun _ hx => σ.stdSimplexAff_subset_extensionDomain (prismSpace_mem_stdSimplexAff i hx),
    hF.comp_contMDiffOn ((contDiff_prismTime i).contMDiff.contMDiffOn.prodMk
      (σ.contMDiffOn_extension.comp (contDiff_prismSpace i).contMDiff.contMDiffOn
        fun _ hx => hx)),
    fun x => congrArg (fun z => F (prismTime i x, z))
      (σ.extension_apply ⟨prismSpace i x, prismSpace_mem_stdSimplexAff i x.2⟩)⟩

theorem prismSimplex_apply {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F) {n : ℕ}
    (σ : SmoothSimplex I M n) (i : Fin (n + 1)) (x : stdSimplexAff (n + 1)) :
    (prismSimplex hF σ i).1 x =
      F (prismTime i x, σ.1 ⟨prismSpace i x, prismSpace_mem_stdSimplexAff i x.2⟩) :=
  rfl

private theorem homotopy_value_congr {X : Type*} (F : ℝ × M → X) {k : ℕ} (σ : SmoothSimplex I M k)
    {a b : ℝ} {x z : Fin k → ℝ} (hx : x ∈ stdSimplexAff k) (hz : z ∈ stdSimplexAff k)
    (hab : a = b) (hxz : x = z) : F (a, σ.1 ⟨x, hx⟩) = F (b, σ.1 ⟨z, hz⟩) := by
  subst hab
  subst hxz
  rfl

variable {F : ℝ × M → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F)

theorem prismSimplex_face_low {m : ℕ} (σ : SmoothSimplex I M (m + 1)) {j : Fin (m + 1)}
    {q : Fin (m + 2)} (h : q ≤ j.castSucc) :
    (prismSimplex hF σ j.succ).face q.castSucc = prismSimplex hF (σ.face q) j :=
  SmoothSimplex.ext fun y => homotopy_value_congr F σ _ _
    (prismTime_faceMap_low h y.1) (prismSpace_faceMap_low h y.1)

theorem prismSimplex_face_high {m : ℕ} (σ : SmoothSimplex I M (m + 1)) {j : Fin (m + 1)}
    {q : Fin (m + 2)} (h : j.castSucc < q) :
    (prismSimplex hF σ j.castSucc).face q.succ = prismSimplex hF (σ.face q) j :=
  SmoothSimplex.ext fun y => homotopy_value_congr F σ _ _
    (prismTime_faceMap_high h y.1) (prismSpace_faceMap_high h y.1)

theorem prismSimplex_face_diag {n : ℕ} (σ : SmoothSimplex I M n) (j : Fin n) :
    (prismSimplex hF σ j.castSucc).face j.castSucc.succ =
      (prismSimplex hF σ j.succ).face j.succ.castSucc :=
  SmoothSimplex.ext fun y => homotopy_value_congr F σ _ _
    (prismTime_faceMap_diag j y.1) (prismSpace_faceMap_diag j y.1)

theorem prismSimplex_face_zero {n : ℕ} (σ : SmoothSimplex I M n) :
    (prismSimplex hF σ 0).face 0 = σ.pushforward (fun x => F (1, x)) (contMDiff_slice hF 1) :=
  SmoothSimplex.ext fun y => homotopy_value_congr F σ _ y.2
    (prismTime_zero_faceMap_zero y.1) (prismSpace_zero_faceMap_zero y.1)

theorem prismSimplex_face_last {n : ℕ} (σ : SmoothSimplex I M n) :
    (prismSimplex hF σ (Fin.last n)).face (Fin.last (n + 1)) =
      σ.pushforward (fun x => F (0, x)) (contMDiff_slice hF 0) :=
  SmoothSimplex.ext fun y => homotopy_value_congr F σ _ y.2
    (prismTime_last_faceMap_last y.1) (prismSpace_last_faceMap_last y.1)

/-- The prism operator `(P c) σ = ∑ᵢ (-1)^i c (F ∘ (id × σ) ∘ ρᵢ)`. -/
def prismOperator (n : ℕ) : SmoothCochain I' N (n + 1) →ₗ[ℝ] SmoothCochain I M n where
  toFun c σ := ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * c (prismSimplex hF σ i)
  map_add' f g := by
    funext σ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem prismOperator_apply (n : ℕ) (c : SmoothCochain I' N (n + 1)) (σ : SmoothSimplex I M n) :
    prismOperator hF n c σ = ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * c (prismSimplex hF σ i) :=
  rfl

/-- The chain homotopy identity in degree `0`: `P δ = F₁^# - F₀^#`. -/
theorem prismOperator_smoothCoboundary_zero (c : SmoothCochain I' N 0) :
    prismOperator hF 0 (smoothCoboundary 0 c) =
      smoothPullback (fun x => F (1, x)) (contMDiff_slice hF 1) 0 c -
        smoothPullback (fun x => F (0, x)) (contMDiff_slice hF 0) 0 c := by
  funext σ
  have h := prism_double_sum (n := 0) (fun i p => c ((prismSimplex hF σ i).face p))
    (fun j _ => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
  simp only [Fin.sum_univ_zero, mul_zero, Finset.sum_const_zero, add_zero] at h
  rw [prismSimplex_face_zero, prismSimplex_face_last] at h
  exact h

/-- The chain homotopy identity in positive degree: `δ P + P δ = F₁^# - F₀^#`. -/
theorem smoothCoboundary_prismOperator_add (m : ℕ) (c : SmoothCochain I' N (m + 1)) :
    smoothCoboundary m (prismOperator hF m c) +
        prismOperator hF (m + 1) (smoothCoboundary (m + 1) c) =
      smoothPullback (fun x => F (1, x)) (contMDiff_slice hF 1) (m + 1) c -
        smoothPullback (fun x => F (0, x)) (contMDiff_slice hF 0) (m + 1) c := by
  funext σ
  have h := prism_double_sum (n := m + 1) (fun i p => c ((prismSimplex hF σ i).face p))
    (fun j q => c (prismSimplex hF (σ.face q) j))
    (fun j q hq => congrArg c (prismSimplex_face_low hF σ hq))
    (fun j q hq => congrArg c (prismSimplex_face_high hF σ hq))
    (fun j => congrArg c (prismSimplex_face_diag hF σ j))
  rw [prismSimplex_face_zero, prismSimplex_face_last] at h
  rw [Pi.add_apply, add_comm]
  exact h

/-! ### The induced map on smooth singular cohomology -/

private theorem smoothCocycleClass_homologyι' (k : ℕ)
    (α : (smoothCoboundary (I := I) (M := M) k).ker) :
    (smoothCochainComplex I M).homologyι k (smoothCocycleClass k α) =
      (smoothCochainComplex I M).pOpcycles k (α : SmoothCochain I M k) := by
  let C := smoothCochainComplex I M
  let incl : ModuleCat.of ℝ (smoothCoboundary (I := I) (M := M) k).ker ⟶ C.X k :=
    ModuleCat.ofHom (smoothCoboundary k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : SmoothCochain I M k) = 0
    rw [smoothCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- In degree `0` the class map is injective: there are no coboundaries. -/
theorem smoothCocycleClass_zero_injective :
    Function.Injective (smoothCocycleClass (I := I) (M := M) 0) := by
  intro α β h
  let C := smoothCochainComplex I M
  have h1 : C.pOpcycles 0 (α : SmoothCochain I M 0) = C.pOpcycles 0 (β : SmoothCochain I M 0) := by
    rw [← smoothCocycleClass_homologyι', ← smoothCocycleClass_homologyι', h]
  have h2 := (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc 0) _ _).1 h1
  change (α : SmoothCochain I M 0) - β ∈
    (C.d ((ComplexShape.up ℕ).prev 0) 0).hom.range at h2
  rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h2
  have h3 : (α : SmoothCochain I M 0) - β = 0 := h2
  exact Subtype.ext (sub_eq_zero.1 h3)

/-- The pullback of smooth singular cocycles along a smooth map. -/
def smoothPullbackCocycle (f : M → N) (hf : ContMDiff I I' ∞ f) (k : ℕ) :
    (smoothCoboundary (I := I') (M := N) k).ker →ₗ[ℝ]
      (smoothCoboundary (I := I) (M := M) k).ker :=
  ((smoothPullback f hf k).comp (smoothCoboundary k).ker.subtype).codRestrict _ fun α => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      smoothCoboundary_smoothPullback]
    have hα : smoothCoboundary k (α : SmoothCochain I' N k) = 0 := α.property
    rw [hα, map_zero]

theorem smoothPullbackCocycle_apply (f : M → N) (hf : ContMDiff I I' ∞ f) (k : ℕ)
    (α : (smoothCoboundary (I := I') (M := N) k).ker) :
    (smoothPullbackCocycle f hf k α : SmoothCochain I M k) = smoothPullback f hf k α :=
  rfl

private theorem ker_smoothCocycleClass_le (f : M → N) (hf : ContMDiff I I' ∞ f) (k : ℕ) :
    LinearMap.ker (smoothCocycleClass (I := I') (M := N) k) ≤
      LinearMap.ker (smoothCocycleClass k ∘ₗ smoothPullbackCocycle f hf k) := by
  intro α hα
  rw [LinearMap.mem_ker] at hα ⊢
  rw [LinearMap.comp_apply]
  cases k with
  | zero =>
    have h0 : α = 0 := smoothCocycleClass_zero_injective (by rw [hα, map_zero])
    rw [h0, map_zero, map_zero]
  | succ k =>
    obtain ⟨γ, hγ⟩ := (smoothCocycleClass_eq_iff k α 0).1 (by rw [hα, map_zero])
    rw [← map_zero (smoothCocycleClass (I := I) (M := M) (k + 1))]
    refine (smoothCocycleClass_eq_iff k _ 0).2 ⟨smoothPullback f hf k γ, ?_⟩
    rw [smoothCoboundary_smoothPullback, hγ, smoothPullbackCocycle_apply]
    simp

/-- The map induced on smooth singular cohomology by a smooth map `f : M → N`. -/
def smoothCohomologyMap (f : M → N) (hf : ContMDiff I I' ∞ f) (k : ℕ) :
    smoothSingularCohomology I' N k →ₗ[ℝ] smoothSingularCohomology I M k :=
  (LinearMap.ker (smoothCocycleClass (I := I') (M := N) k)).liftQ
      (smoothCocycleClass k ∘ₗ smoothPullbackCocycle f hf k) (ker_smoothCocycleClass_le f hf k) ∘ₗ
    ((smoothCocycleClass k).quotKerEquivOfSurjective
      (smoothCocycleClass_surjective k)).symm.toLinearMap

/-- The defining property of the induced map: the class of a cocycle `α` goes to the class
of `f^# α`. -/
theorem smoothCohomologyMap_smoothCocycleClass (f : M → N) (hf : ContMDiff I I' ∞ f) (k : ℕ)
    (α : (smoothCoboundary (I := I') (M := N) k).ker) :
    smoothCohomologyMap f hf k (smoothCocycleClass k α) =
      smoothCocycleClass k (smoothPullbackCocycle f hf k α) := by
  rw [smoothCohomologyMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply, LinearMap.comp_apply]

/-! ### Homotopy invariance -/

/-- The two ends of a smooth homotopy pull back a cocycle to cohomologous cocycles. -/
theorem smoothCocycleClass_smoothPullbackCocycle_slice (k : ℕ)
    (α : (smoothCoboundary (I := I') (M := N) k).ker) :
    smoothCocycleClass k (smoothPullbackCocycle (fun x => F (1, x)) (contMDiff_slice hF 1) k α) =
      smoothCocycleClass k
        (smoothPullbackCocycle (fun x => F (0, x)) (contMDiff_slice hF 0) k α) := by
  have hα : smoothCoboundary k (α : SmoothCochain I' N k) = 0 := α.property
  cases k with
  | zero =>
    congr 1
    apply Subtype.ext
    rw [smoothPullbackCocycle_apply, smoothPullbackCocycle_apply, ← sub_eq_zero,
      ← prismOperator_smoothCoboundary_zero hF, hα, map_zero]
  | succ m =>
    refine (smoothCocycleClass_eq_iff m _ _).2 ⟨prismOperator hF m α, ?_⟩
    rw [smoothPullbackCocycle_apply, smoothPullbackCocycle_apply,
      ← smoothCoboundary_prismOperator_add hF, hα, map_zero, add_zero]

/-- **Homotopy invariance**: the two ends of a smooth homotopy induce the same map on smooth
singular cohomology. -/
theorem smoothCohomologyMap_slice_one_eq_slice_zero (k : ℕ) :
    smoothCohomologyMap (fun x => F (1, x)) (contMDiff_slice hF 1) k =
      smoothCohomologyMap (fun x => F (0, x)) (contMDiff_slice hF 0) k := by
  apply LinearMap.ext
  intro x
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective k x
  rw [smoothCohomologyMap_smoothCocycleClass, smoothCohomologyMap_smoothCocycleClass,
    smoothCocycleClass_smoothPullbackCocycle_slice hF]

omit hF in
/-- **Homotopy invariance**: smoothly homotopic maps induce the same map on smooth singular
cohomology. -/
theorem smoothCohomologyMap_eq_of_homotopy {f g : M → N} (hf : ContMDiff I I' ∞ f)
    (hg : ContMDiff I I' ∞ g) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ F)
    (h0 : ∀ x, F (0, x) = f x) (h1 : ∀ x, F (1, x) = g x) (k : ℕ) :
    smoothCohomologyMap f hf k = smoothCohomologyMap g hg k := by
  obtain rfl : f = fun x => F (0, x) := funext fun x => (h0 x).symm
  obtain rfl : g = fun x => F (1, x) := funext fun x => (h1 x).symm
  exact (smoothCohomologyMap_slice_one_eq_slice_zero hF k).symm

end Manifold

/-! ### Smoothly contractible manifolds -/

section Contractible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The constant smooth singular simplex at a point. -/
def SmoothSimplex.const (c : M) (k : ℕ) : SmoothSimplex I M k :=
  SmoothSimplex.ofContMDiff (fun _ => c) contMDiff_const

theorem SmoothSimplex.const_face (c : M) (k : ℕ) (i : Fin (k + 2)) :
    (SmoothSimplex.const (I := I) c (k + 1)).face i = SmoothSimplex.const c k :=
  SmoothSimplex.ext fun _ => rfl

private theorem sum_neg_one_pow_fin (n : ℕ) :
    ∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ) = if Even n then 0 else 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i) n, neg_one_geom_sum]

/-- A degree-zero constant cochain is a cocycle. -/
theorem smoothCoboundary_zero_const (b : ℝ) :
    smoothCoboundary (I := I) (M := M) 0 (fun _ => b) = 0 := by
  funext σ
  rw [smoothCoboundary_apply, Fin.sum_univ_two]
  simp

variable {F : ℝ × M → M} {c : M}

theorem smoothPullback_slice_of_eq_id (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h1 : ∀ x, F (1, x) = x) (k : ℕ) (α : SmoothCochain I M k) :
    smoothPullback (fun x => F (1, x)) (contMDiff_slice hF 1) k α = α := by
  funext σ
  exact congrArg α (SmoothSimplex.ext fun y => h1 (σ.1 y))

theorem smoothPullback_slice_of_eq_const (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c) (k : ℕ) (α : SmoothCochain I M k) :
    smoothPullback (fun x => F (0, x)) (contMDiff_slice hF 0) k α =
      fun _ => α (SmoothSimplex.const c k) := by
  funext σ
  exact congrArg α (SmoothSimplex.ext fun y => h0 (σ.1 y))

/-- On a smoothly contractible manifold every smooth singular cocycle of positive degree is a
coboundary. -/
theorem exists_smoothCoboundary_eq_of_contraction (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c)
    (h1 : ∀ x, F (1, x) = x) (m : ℕ) (α : SmoothCochain I M (m + 1))
    (hα : smoothCoboundary (m + 1) α = 0) :
    ∃ γ : SmoothCochain I M m, smoothCoboundary m γ = α := by
  set a := α (SmoothSimplex.const c (m + 1)) with ha
  have hform := smoothCoboundary_prismOperator_add hF m α
  rw [hα, map_zero, add_zero, smoothPullback_slice_of_eq_id hF h1,
    smoothPullback_slice_of_eq_const hF h0] at hform
  have hc := congrFun hα (SmoothSimplex.const c (m + 2))
  rw [smoothCoboundary_apply, Pi.zero_apply] at hc
  simp only [SmoothSimplex.const_face] at hc
  rw [← ha, ← Finset.sum_mul, sum_neg_one_pow_fin] at hc
  have hconst : smoothCoboundary m (fun _ : SmoothSimplex I M m => a) = fun _ => a := by
    funext σ
    rw [smoothCoboundary_apply, ← Finset.sum_mul, sum_neg_one_pow_fin]
    rcases Nat.even_or_odd m with hm | hm
    · have e2 : Even (m + 2) := by
        obtain ⟨r, hr⟩ := hm
        exact ⟨r + 1, by omega⟩
      have e3 : ¬ Even (m + 1 + 2) := by
        rintro ⟨s, hs⟩
        obtain ⟨r, hr⟩ := hm
        omega
      rw [ite_eq_right e3, one_mul] at hc
      rw [ite_eq_left e2, hc, zero_mul]
    · have e2 : ¬ Even (m + 2) := by
        rintro ⟨s, hs⟩
        obtain ⟨r, hr⟩ := hm
        omega
      rw [ite_eq_right e2, one_mul]
  refine ⟨prismOperator hF m α + fun _ => a, ?_⟩
  rw [map_add, hform, hconst, sub_add_cancel]

/-- On a smoothly contractible manifold a degree-zero cocycle is constant. -/
theorem smoothCocycle_zero_eq_const_of_contraction (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c)
    (h1 : ∀ x, F (1, x) = x) (α : SmoothCochain I M 0) (hα : smoothCoboundary 0 α = 0) :
    α = fun _ => α (SmoothSimplex.const c 0) := by
  have h := prismOperator_smoothCoboundary_zero hF α
  rw [hα, map_zero, smoothPullback_slice_of_eq_id hF h1,
    smoothPullback_slice_of_eq_const hF h0] at h
  exact sub_eq_zero.1 h.symm

/-- On a smoothly contractible manifold the smooth singular cohomology vanishes in positive
degrees. -/
theorem subsingleton_smoothSingularCohomology_of_contraction (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c)
    (h1 : ∀ x, F (1, x) = x) (m : ℕ) :
    Subsingleton (smoothSingularCohomology I M (m + 1)) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective (m + 1) x
  obtain ⟨β, rfl⟩ := smoothCocycleClass_surjective (m + 1) y
  refine (smoothCocycleClass_eq_iff m α β).2
    (exists_smoothCoboundary_eq_of_contraction hF h0 h1 m _ ?_)
  have hα : smoothCoboundary (m + 1) (α : SmoothCochain I M (m + 1)) = 0 := α.property
  have hβ : smoothCoboundary (m + 1) (β : SmoothCochain I M (m + 1)) = 0 := β.property
  rw [map_sub, hα, hβ, sub_zero]

/-- On a smoothly contractible manifold the degree-zero cocycles are the constants. -/
def smoothCocycleZeroEquivOfContraction (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c) (h1 : ∀ x, F (1, x) = x) :
    (smoothCoboundary (I := I) (M := M) 0).ker ≃ₗ[ℝ] ℝ where
  toFun α := (α : SmoothCochain I M 0) (SmoothSimplex.const c 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun b := ⟨fun _ => b, LinearMap.mem_ker.2 (smoothCoboundary_zero_const b)⟩
  left_inv α := Subtype.ext (smoothCocycle_zero_eq_const_of_contraction hF h0 h1 α α.property).symm
  right_inv _ := rfl

/-- On a smoothly contractible manifold the degree-zero smooth singular cohomology is `ℝ`,
via the value of a cocycle on the constant simplex at the base point. -/
def smoothSingularCohomologyZeroEquivOfContraction (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c)
    (h1 : ∀ x, F (1, x) = x) : smoothSingularCohomology I M 0 ≃ₗ[ℝ] ℝ :=
  (LinearEquiv.ofBijective (smoothCocycleClass 0)
      ⟨smoothCocycleClass_zero_injective, smoothCocycleClass_surjective 0⟩).symm.trans
    (smoothCocycleZeroEquivOfContraction hF h0 h1)

theorem smoothSingularCohomologyZeroEquivOfContraction_smoothCocycleClass
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F) (h0 : ∀ x, F (0, x) = c) (h1 : ∀ x, F (1, x) = x)
    (α : (smoothCoboundary (I := I) (M := M) 0).ker) :
    smoothSingularCohomologyZeroEquivOfContraction hF h0 h1 (smoothCocycleClass 0 α) =
      (α : SmoothCochain I M 0) (SmoothSimplex.const c 0) := by
  rw [smoothSingularCohomologyZeroEquivOfContraction, LinearEquiv.trans_apply]
  have h : (LinearEquiv.ofBijective (smoothCocycleClass 0)
      ⟨smoothCocycleClass_zero_injective, smoothCocycleClass_surjective 0⟩).symm
        (smoothCocycleClass 0 α) = α :=
    (LinearEquiv.ofBijective (smoothCocycleClass 0)
      ⟨smoothCocycleClass_zero_injective, smoothCocycleClass_surjective 0⟩).symm_apply_apply α
  rw [h]
  rfl

end Contractible

/-! ### Star-shaped open subsets of a normed space -/

section StarShaped

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : TopologicalSpace.Opens E} {c : E}

/-- The straight-line contraction of a star-shaped open set onto its centre `c`,
reparametrised by a smooth transition function so that it is defined for all times:
`(s, x) ↦ (1 - φ s) • c + φ s • x`. -/
def starContraction (hU : StarConvex ℝ c (U : Set E)) : ℝ × U → U :=
  fun p => ⟨(1 - Real.smoothTransition p.1) • c + Real.smoothTransition p.1 • (p.2 : E),
    hU p.2.2 (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel _ _)⟩

theorem contMDiff_starContraction (hU : StarConvex ℝ c (U : Set E)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (starContraction hU) := by
  intro p
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × U => 1 - Real.smoothTransition p.1) :=
    (contDiff_const.sub Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × U => Real.smoothTransition p.1) :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × U => (p.2 : E)) :=
    contMDiff_subtype_val.comp contMDiff_snd
  exact ((hψ.smul contMDiff_const).add (hφ.smul hx)) p

theorem starContraction_zero (hU : StarConvex ℝ c (U : Set E)) (hc : c ∈ U) (x : U) :
    starContraction hU (0, x) = ⟨c, hc⟩ := by
  apply Subtype.ext
  simp [starContraction, Real.smoothTransition.zero]

theorem starContraction_one (hU : StarConvex ℝ c (U : Set E)) (x : U) :
    starContraction hU (1, x) = x := by
  apply Subtype.ext
  simp [starContraction, Real.smoothTransition.one]

/-- On a star-shaped open subset of a normed space every smooth singular cocycle of positive
degree is a coboundary. -/
theorem exists_smoothCoboundary_eq_of_starConvex (hU : StarConvex ℝ c (U : Set E)) (hc : c ∈ U)
    (m : ℕ) (α : SmoothCochain 𝓘(ℝ, E) U (m + 1)) (hα : smoothCoboundary (m + 1) α = 0) :
    ∃ γ : SmoothCochain 𝓘(ℝ, E) U m, smoothCoboundary m γ = α :=
  exists_smoothCoboundary_eq_of_contraction (contMDiff_starContraction hU)
    (starContraction_zero hU hc) (starContraction_one hU) m α hα

/-- The smooth singular cohomology of a star-shaped open subset of a normed space vanishes in
positive degrees. -/
theorem subsingleton_smoothSingularCohomology_of_starConvex (hU : StarConvex ℝ c (U : Set E))
    (hc : c ∈ U) (m : ℕ) : Subsingleton (smoothSingularCohomology 𝓘(ℝ, E) U (m + 1)) :=
  subsingleton_smoothSingularCohomology_of_contraction (contMDiff_starContraction hU)
    (starContraction_zero hU hc) (starContraction_one hU) m

/-- On a star-shaped open subset of a normed space a degree-zero cocycle is constant. -/
theorem smoothCocycle_zero_eq_const_of_starConvex (hU : StarConvex ℝ c (U : Set E)) (hc : c ∈ U)
    (α : SmoothCochain 𝓘(ℝ, E) U 0) (hα : smoothCoboundary 0 α = 0) :
    α = fun _ => α (SmoothSimplex.const ⟨c, hc⟩ 0) :=
  smoothCocycle_zero_eq_const_of_contraction (contMDiff_starContraction hU)
    (starContraction_zero hU hc) (starContraction_one hU) α hα

/-- The degree-zero smooth singular cohomology of a star-shaped open subset of a normed space
is `ℝ`. -/
def smoothSingularCohomologyZeroEquivOfStarConvex (hU : StarConvex ℝ c (U : Set E))
    (hc : c ∈ U) : smoothSingularCohomology 𝓘(ℝ, E) U 0 ≃ₗ[ℝ] ℝ :=
  smoothSingularCohomologyZeroEquivOfContraction (contMDiff_starContraction hU)
    (starContraction_zero hU hc) (starContraction_one hU)

end StarShaped

end IndexTheory.DeRham
