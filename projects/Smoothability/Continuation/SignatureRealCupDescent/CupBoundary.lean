import Continuation.SignatureRealCup.CupCochain

/-! Face restrictions and the graded Leibniz rule for the original real simplicial cup. -/
noncomputable section
open CategoryTheory
open scoped Simplicial
namespace IndexTheory.DeRham
universe u
variable {X : SSet.{u}}

private theorem subinterval_comp_δ_of_eq {s a N : ℕ} (i : Fin (N + 2)) (j : Fin (a + 2))
    (hij : (i : ℕ) = s + j) (h : s + a ≤ N) :
    SimplexCategory.subinterval s a h ≫ SimplexCategory.δ i =
      SimplexCategory.δ j ≫ SimplexCategory.subinterval s (a + 1) (by omega) := by
  ext m
  have hm : (m : ℕ) < a + 1 := m.isLt
  change (i.succAbove ⟨m.val + s, by omega⟩).val = (j.succAbove m).val + s
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private theorem subinterval_comp_δ_of_le {s a N : ℕ} (i : Fin (N + 2)) (hi : (i : ℕ) ≤ s)
    (h : s + a ≤ N) :
    SimplexCategory.subinterval s a h ≫ SimplexCategory.δ i =
      SimplexCategory.subinterval (s + 1) a (by omega) := by
  ext m
  have hm : (m : ℕ) < a + 1 := m.isLt
  change (i.succAbove ⟨m.val + s, by omega⟩).val = m.val + (s + 1)
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private theorem subinterval_comp_δ_of_lt {s a N : ℕ} (i : Fin (N + 2))
    (hi : s + a + 1 ≤ (i : ℕ)) (h : s + a ≤ N) :
    SimplexCategory.subinterval s a h ≫ SimplexCategory.δ i =
      SimplexCategory.subinterval s a (by omega) := by
  ext m
  have hm : (m : ℕ) < a + 1 := m.isLt
  change (i.succAbove ⟨m.val + s, by omega⟩).val = m.val + s
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private theorem δ_last_comp_subinterval {s a N : ℕ} (h : s + a + 1 ≤ N) :
    SimplexCategory.δ (Fin.last (a + 1)) ≫ SimplexCategory.subinterval s (a + 1) h =
      SimplexCategory.subinterval s a (by omega) := by
  ext m
  have hm : (m : ℕ) < a + 1 := m.isLt
  change ((Fin.last (a + 1)).succAbove m).val + s = m.val + s
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ,
    Fin.val_last]
  split_ifs <;> omega

private theorem δ_zero_comp_subinterval {s a N : ℕ} (h : s + a + 1 ≤ N) :
    SimplexCategory.δ (0 : Fin (a + 2)) ≫ SimplexCategory.subinterval s (a + 1) h =
      SimplexCategory.subinterval (s + 1) a (by omega) := by
  ext m
  have hm : (m : ℕ) < a + 1 := m.isLt
  change ((0 : Fin (a + 2)).succAbove m).val + s = m.val + (s + 1)
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ,
    Fin.val_zero]
  split_ifs <;> omega

theorem ssetSub_δ_of_eq {N : ℕ} (σ : X _⦋N + 1⦌) (s a : ℕ) (i : Fin (N + 2))
    (j : Fin (a + 2)) (hij : (i : ℕ) = s + j) (h : s + a ≤ N) :
    ssetSub (X.δ i σ) s a h = X.δ j (ssetSub σ s (a + 1) (by omega)) := by
  have hc := congrArg (fun θ : ⦋a⦌ ⟶ ⦋N + 1⦌ => X.map θ.op σ)
    (subinterval_comp_δ_of_eq i j hij h)
  simpa only [ssetSub, SimplicialObject.δ, op_comp, Functor.map_comp, types_comp_apply]
    using hc

theorem ssetSub_δ_of_le {N : ℕ} (σ : X _⦋N + 1⦌) (s a : ℕ) (i : Fin (N + 2))
    (hi : (i : ℕ) ≤ s) (h : s + a ≤ N) :
    ssetSub (X.δ i σ) s a h = ssetSub σ (s + 1) a (by omega) := by
  have hc := congrArg (fun θ : ⦋a⦌ ⟶ ⦋N + 1⦌ => X.map θ.op σ)
    (subinterval_comp_δ_of_le i hi h)
  simpa only [ssetSub, SimplicialObject.δ, op_comp, Functor.map_comp, types_comp_apply]
    using hc

theorem ssetSub_δ_of_lt {N : ℕ} (σ : X _⦋N + 1⦌) (s a : ℕ) (i : Fin (N + 2))
    (hi : s + a + 1 ≤ (i : ℕ)) (h : s + a ≤ N) :
    ssetSub (X.δ i σ) s a h = ssetSub σ s a (by omega) := by
  have hc := congrArg (fun θ : ⦋a⦌ ⟶ ⦋N + 1⦌ => X.map θ.op σ)
    (subinterval_comp_δ_of_lt i hi h)
  simpa only [ssetSub, SimplicialObject.δ, op_comp, Functor.map_comp, types_comp_apply]
    using hc

theorem δ_last_ssetSub {N : ℕ} (σ : X _⦋N⦌) (s a : ℕ) (h : s + a + 1 ≤ N) :
    X.δ (Fin.last (a + 1)) (ssetSub σ s (a + 1) h) = ssetSub σ s a (by omega) := by
  have hc := congrArg (fun θ : ⦋a⦌ ⟶ ⦋N⦌ => X.map θ.op σ) (δ_last_comp_subinterval h)
  simpa only [ssetSub, SimplicialObject.δ, op_comp, Functor.map_comp, types_comp_apply]
    using hc

theorem δ_zero_ssetSub {N : ℕ} (σ : X _⦋N⦌) (s a : ℕ) (h : s + a + 1 ≤ N) :
    X.δ 0 (ssetSub σ s (a + 1) h) = ssetSub σ (s + 1) a (by omega) := by
  have hc := congrArg (fun θ : ⦋a⦌ ⟶ ⦋N⦌ => X.map θ.op σ) (δ_zero_comp_subinterval h)
  simpa only [ssetSub, SimplicialObject.δ, op_comp, Functor.map_comp, types_comp_apply]
    using hc

private theorem sum_fin_split {N : ℕ} (a b : ℕ) (h : a + b = N) (T : Fin N → ℝ) :
    ∑ i, T i = ∑ i : Fin a, T ⟨i, by have := i.isLt; omega⟩ +
      ∑ j : Fin b, T ⟨a + j, by have := j.isLt; omega⟩ := by
  subst h
  rw [Fin.sum_univ_add]
  rfl

/-- **Leibniz rule** for the cup product: `δ (f ∪ g) = δ f ∪ g + (-1)^p f ∪ δ g`. -/
theorem ssetCoboundary_ssetCupTo (p q N : ℕ) (hN : p + q = N) (f : SSetCochain X p)
    (g : SSetCochain X q) :
    ssetCoboundary X N (ssetCupTo N hN f g) =
      ssetCupTo (N + 1) (by omega) (ssetCoboundary X p f) g +
        (-1 : ℝ) ^ p • ssetCupTo (N + 1) (by omega) f (ssetCoboundary X q g) := by
  subst hN
  funext σ
  have hL : ssetCoboundary X (p + q) (ssetCupTo (p + q) rfl f g) σ =
      ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
          (f (X.δ k.castSucc (ssetSub σ 0 (p + 1) (by omega))) *
            g (ssetSub σ (p + 1) q (by omega))) +
        ∑ k : Fin (q + 1), (-1 : ℝ) ^ (p + 1 + (k : ℕ)) *
          (f (ssetSub σ 0 p (by omega)) * g (X.δ k.succ (ssetSub σ p (q + 1) (by omega)))) := by
    rw [ssetCoboundary_apply, sum_fin_split (N := p + q + 2) (p + 1) (q + 1) (by omega)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have := k.isLt
      rw [ssetCupTo_apply,
        ssetSub_δ_of_eq σ 0 p ⟨k, by omega⟩ k.castSucc (by simp) (by omega),
        ssetSub_δ_of_le σ p q ⟨k, by omega⟩ (by dsimp only; omega) (by omega)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have := k.isLt
      rw [ssetCupTo_apply,
        ssetSub_δ_of_lt σ 0 p ⟨p + 1 + k, by omega⟩ (by dsimp only; omega) (by omega),
        ssetSub_δ_of_eq σ p q ⟨p + 1 + k, by omega⟩ k.succ
          (by simp only [Fin.val_succ]; omega) (by omega)]
  have hR1 : ssetCoboundary X p f (ssetSub σ 0 (p + 1) (by omega)) =
      ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
          f (X.δ k.castSucc (ssetSub σ 0 (p + 1) (by omega))) +
        (-1 : ℝ) ^ (p + 1) * f (ssetSub σ 0 p (by omega)) := by
    rw [ssetCoboundary_apply, Fin.sum_univ_castSucc, δ_last_ssetSub σ 0 p (by omega)]
    simp only [Fin.val_castSucc, Fin.val_last]
  have hR2 : ssetCoboundary X q g (ssetSub σ p (q + 1) (by omega)) =
      g (ssetSub σ (p + 1) q (by omega)) +
        ∑ k : Fin (q + 1), (-1 : ℝ) ^ ((k : ℕ) + 1) *
          g (X.δ k.succ (ssetSub σ p (q + 1) (by omega))) := by
    rw [ssetCoboundary_apply, Fin.sum_univ_succ, δ_zero_ssetSub σ p q (by omega)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  rw [hL, Pi.add_apply, Pi.smul_apply, ssetCupTo_apply, ssetCupTo_apply, hR1, hR2, smul_eq_mul]
  have h1 : ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
        (f (X.δ k.castSucc (ssetSub σ 0 (p + 1) (by omega))) *
          g (ssetSub σ (p + 1) q (by omega))) =
      (∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
          f (X.δ k.castSucc (ssetSub σ 0 (p + 1) (by omega)))) *
        g (ssetSub σ (p + 1) q (by omega)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k : Fin (q + 1), (-1 : ℝ) ^ (p + 1 + (k : ℕ)) *
        (f (ssetSub σ 0 p (by omega)) * g (X.δ k.succ (ssetSub σ p (q + 1) (by omega)))) =
      (-1 : ℝ) ^ p * (f (ssetSub σ 0 p (by omega)) *
        ∑ k : Fin (q + 1), (-1 : ℝ) ^ ((k : ℕ) + 1) *
          g (X.δ k.succ (ssetSub σ p (q + 1) (by omega)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2]
  ring

theorem ssetCupTo_cocycle (p q N : ℕ) (hN : p + q = N) (f : SSetCochain X p)
    (g : SSetCochain X q) (hf : ssetCoboundary X p f = 0) (hg : ssetCoboundary X q g = 0) :
    ssetCoboundary X N (ssetCupTo N hN f g) = 0 := by
  rw [ssetCoboundary_ssetCupTo p q N hN, hf, hg]
  simp

theorem ssetCupTo_coboundary_left (p q N : ℕ) (hN : p + q = N) (h : SSetCochain X p)
    (g : SSetCochain X q) (hg : ssetCoboundary X q g = 0) :
    ssetCupTo (N + 1) (by omega) (ssetCoboundary X p h) g =
      ssetCoboundary X N (ssetCupTo N hN h g) := by
  rw [ssetCoboundary_ssetCupTo p q N hN, hg]
  simp

theorem ssetCupTo_coboundary_right (p q N : ℕ) (hN : p + q = N) (f : SSetCochain X p)
    (hf : ssetCoboundary X p f = 0) (h : SSetCochain X q) :
    ssetCupTo (N + 1) (by omega) f (ssetCoboundary X q h) =
      (-1 : ℝ) ^ p • ssetCoboundary X N (ssetCupTo N hN f h) := by
  rw [ssetCoboundary_ssetCupTo p q N hN, hf, map_zero, LinearMap.zero_apply, zero_add,
    smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end IndexTheory.DeRham
