/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.AreaMultiplier

/-! # Uniform remainder for the area multiplier of a plane

Source: DG Stacks, geometric measure theory, page `plane-jacobian`, section `#gram`.

Let `E` be a finite-dimensional real inner product space, `S` an `m`-dimensional subspace with
orthonormal basis `e₁, …, eₘ`, and `B : E → E` linear with `‖B x‖ ≤ K ‖x‖`. The area multiplier
of `x ↦ x + s B x` on `S` is `J(s) = normDet ((1 + s B) ∘ S.subtype) = √det G(s)`, and
`RicciFlow.MeasureTheory.AreaMultiplier.hasDerivAt_normDet` gives `J'(0) = div_S B = ∑ᵢ ⟪eᵢ, B eᵢ⟫`.

**Theorem.** There are `s₀ > 0` and `C`, depending only on `m` and `K` (not on `E`, `S`, `e` or
`B`), such that for `|s| ≤ s₀`

  `|J(s) - 1| ≤ C |s|`  and  `|J(s) - 1 - s div_S B| ≤ C s²`.

We take `L = 2|K| + K² + 1`, `s₀ = 1 / L`, `R = (m! + m²) 2ᵐ L² + m K²`, `Q = R + 2m|K|` and
`C = Q + Q² + R`.

*Proof.* In the basis `e`, `G(s) = I + A` with `A = s M + s² N`,
`Mᵢⱼ = ⟪eᵢ, B eⱼ⟫ + ⟪B eᵢ, eⱼ⟫` and `Nᵢⱼ = ⟪B eᵢ, B eⱼ⟫`. Cauchy–Schwarz and `‖eᵢ‖ = 1` give
`|Mᵢⱼ| ≤ 2|K|` and `|Nᵢⱼ| ≤ K²`, so `|Aᵢⱼ| ≤ a := |s| L ≤ 1` whatever `S` is.
For any `m × m` matrix with entries bounded by `a ≤ 1`,
`|det (I + A) - 1 - tr A| ≤ (m! + m²) 2ᵐ a²` (`abs_det_one_add_sub_le`): in the Leibniz expansion
each non-identity permutation moves two indices, so its product has two factors of size `≤ a`
and the others of size `≤ 2`; the identity term `∏ (1 + Aᵢᵢ)` differs from `1 + ∑ Aᵢᵢ` by at most
`m² 2ᵐ a²`. Since `tr A = 2 s div_S B + s² tr N` and `|tr N| ≤ m K²`, we get
`|J² - 1 - 2 s div_S B| ≤ R s²`, hence `|J² - 1| ≤ Q |s|`. Because `J ≥ 0`,
`|J - 1| ≤ |J - 1| (J + 1) = |J² - 1|`, and the identity
`J - 1 - s div_S B = (J² - 1 - 2 s div_S B)/2 - (J - 1)²/2` gives the second bound. ∎

The constant must depend on `K`: for `E = S = ℝ` and `B = c • 1` with `c ≥ 0`,
`J(s) = 1 + c s` for `s ≥ 0`, so `|J(s) - 1| = c |s|` (see the checks file).
-/

namespace RicciFlow.MeasureTheory.AreaMultiplier

/-- **Product of factors near `1`.** If `|xᵢ| ≤ a ≤ 1` for `i ∈ T` and `n = card T`, then
`|∏ᵢ (1 + xᵢ) - 1| ≤ n 2ⁿ a` and `|∏ᵢ (1 + xᵢ) - 1 - ∑ᵢ xᵢ| ≤ n² 2ⁿ a²`.
Induction on `T`: adding a factor `1 + xⱼ` adds `xⱼ (P - 1)` to the second-order error; `a ≤ 1`
keeps the first-order constant below `(n + 1) 2ⁿ⁺¹`. -/
theorem abs_prod_one_add_sub_le {ι : Type*} (T : Finset ι) (x : ι → ℝ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : ∀ i, |x i| ≤ a) :
    |∏ i ∈ T, (1 + x i) - 1| ≤ T.card * 2 ^ T.card * a ∧
      |∏ i ∈ T, (1 + x i) - 1 - ∑ i ∈ T, x i| ≤ T.card ^ 2 * 2 ^ T.card * a ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    set P := ∏ i ∈ T, (1 + x i)
    set Q := ∑ i ∈ T, x i
    set n : ℕ := T.card
    have hxj := hx j
    have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hP : |P| ≤ 1 + n * 2 ^ n * a := by
      have := abs_sub_abs_le_abs_sub P 1; rw [abs_one] at this; linarith
    have hxP : |x j * P| ≤ a * (1 + n * 2 ^ n * a) := by
      rw [abs_mul]; exact mul_le_mul hxj hP (abs_nonneg _) ha0
    have hx1 : |x j * (P - 1)| ≤ a * (n * 2 ^ n * a) := by
      rw [abs_mul]; exact mul_le_mul hxj h1 (abs_nonneg _) ha0
    push_cast
    constructor
    · have e : (1 + x j) * P - 1 = (P - 1) + x j * P := by ring
      rw [e]
      calc |(P - 1) + x j * P| ≤ |P - 1| + |x j * P| := abs_add_le _ _
        _ ≤ n * 2 ^ n * a + a * (1 + n * 2 ^ n * a) := add_le_add h1 hxP
        _ ≤ (n + 1) * 2 ^ (n + 1) * a := by
          rw [pow_succ (2 : ℝ) n]
          have : n * 2 ^ n * a * a ≤ n * 2 ^ n * a := by
            have : 0 ≤ (n : ℝ) * 2 ^ n * a := by positivity
            nlinarith
          nlinarith
    · have e : (1 + x j) * P - 1 - (x j + Q) = (P - 1 - Q) + x j * (P - 1) := by ring
      rw [e]
      calc |(P - 1 - Q) + x j * (P - 1)| ≤ |P - 1 - Q| + |x j * (P - 1)| := abs_add_le _ _
        _ ≤ n ^ 2 * 2 ^ n * a ^ 2 + a * (n * 2 ^ n * a) := add_le_add h2 hx1
        _ ≤ (n + 1) ^ 2 * 2 ^ (n + 1) * a ^ 2 := by
          rw [pow_succ (2 : ℝ) n]
          have : (0 : ℝ) ≤ 2 ^ n * a ^ 2 := by positivity
          nlinarith [mul_nonneg hn this, mul_nonneg (mul_nonneg hn hn) this]

/-- **Non-identity Leibniz terms are quadratic.** If every entry of `A` satisfies `|Aᵢⱼ| ≤ a ≤ 1`
and `σ ≠ 1`, then `|∏ᵢ (1 + A)_{σ i, i}| ≤ 2ᵐ a²`. A point `i` with `σ i ≠ i` and its image
`σ i` (also moved, by injectivity) give two off-diagonal factors `≤ a`; every other factor is
`≤ 1 + a ≤ 2`. -/
theorem abs_prod_perm_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hA : ∀ i j, |A i j| ≤ a) (σ : Equiv.Perm (Fin m)) (hσ : σ ≠ 1) :
    |∏ i, (1 + A) (σ i) i| ≤ 2 ^ m * a ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra h; push Not at h; exact hσ (Equiv.ext h)
  have hj : σ (σ i) ≠ σ i := fun h => hi (σ.injective h)
  have hent : ∀ k l, |(1 + A) k l| ≤ 2 := by
    intro k l
    rw [Matrix.add_apply]
    have h1 : |(1 : Matrix (Fin m) (Fin m) ℝ) k l| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have := abs_add_le ((1 : Matrix (Fin m) (Fin m) ℝ) k l) (A k l)
    linarith [hA k l]
  have hoff : ∀ k, σ k ≠ k → |(1 + A) (σ k) k| ≤ a := by
    intro k hk
    rw [Matrix.add_apply, Matrix.one_apply_ne hk, zero_add]; exact hA _ _
  have hmem : σ i ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hmem,
    abs_mul, abs_mul]
  have hrest : |∏ k ∈ (Finset.univ.erase i).erase (σ i), (1 + A) (σ k) k| ≤ 2 ^ m := by
    rw [Finset.abs_prod]
    calc ∏ k ∈ (Finset.univ.erase i).erase (σ i), |(1 + A) (σ k) k|
        ≤ ∏ _k ∈ (Finset.univ.erase i).erase (σ i), (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => hent _ _
      _ = 2 ^ ((Finset.univ.erase i).erase (σ i)).card := Finset.prod_const _
      _ ≤ 2 ^ m := by
          apply pow_le_pow_right₀ (by norm_num)
          calc _ ≤ (Finset.univ : Finset (Fin m)).card :=
                (Finset.card_le_card (Finset.erase_subset _ _)).trans
                  (Finset.card_le_card (Finset.erase_subset _ _))
            _ = m := by simp
  have e1 := hoff i hi
  have e2 := hoff (σ i) hj
  have : 0 ≤ |(1 + A) (σ (σ i)) (σ i)| := abs_nonneg _
  calc |(1 + A) (σ i) i| * (|(1 + A) (σ (σ i)) (σ i)| *
        |∏ k ∈ (Finset.univ.erase i).erase (σ i), (1 + A) (σ k) k|)
      ≤ a * (a * 2 ^ m) := by gcongr
    _ = 2 ^ m * a ^ 2 := by ring

/-- **Determinant near the identity.** For an `m × m` real matrix with `|Aᵢⱼ| ≤ a ≤ 1`,
`|det (1 + A) - 1 - tr A| ≤ (m! + m²) 2ᵐ a²`. The identity permutation contributes
`∏ (1 + Aᵢᵢ)` (`abs_prod_one_add_sub_le`); the other `m! - 1` permutations are bounded by
`abs_prod_perm_le`. The constant depends only on `m`. -/
theorem abs_det_one_add_sub_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hA : ∀ i j, |A i j| ≤ a) :
    |(1 + A).det - 1 - A.trace| ≤ (m.factorial + m ^ 2) * 2 ^ m * a ^ 2 := by
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  have hid : Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) • ∏ i, (1 + A) ((1 : Equiv.Perm (Fin m)) i) i
      = ∏ i, (1 + A i i) := by
    simp [Matrix.add_apply, Matrix.one_apply_eq]
  rw [hid]
  have hdiag := (abs_prod_one_add_sub_le Finset.univ (fun i => A i i) ha0 ha1 fun i => hA i i).2
  simp only [Finset.card_univ, Fintype.card_fin] at hdiag
  have hsum : |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
      Equiv.Perm.sign σ • ∏ i, (1 + A) (σ i) i| ≤ m.factorial * 2 ^ m * a ^ 2 := by
    calc _ ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
          |Equiv.Perm.sign σ • ∏ i, (1 + A) (σ i) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)), 2 ^ m * a ^ 2 := by
          apply Finset.sum_le_sum
          intro σ hσ
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          · rw [h]; simpa using abs_prod_perm_le A ha0 ha1 hA σ (Finset.ne_of_mem_erase hσ)
      _ ≤ m.factorial * 2 ^ m * a ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          gcongr
          calc (Finset.univ.erase (1 : Equiv.Perm (Fin m))).card
              ≤ (Finset.univ : Finset (Equiv.Perm (Fin m))).card :=
                Finset.card_le_card (Finset.erase_subset _ _)
            _ = m.factorial := by simp [Fintype.card_perm]
  have htr : A.trace = ∑ i, A i i := rfl
  rw [htr]
  have e : ∏ i, (1 + A i i) + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
      Equiv.Perm.sign σ • ∏ i, (1 + A) (σ i) i - 1 - ∑ i, A i i =
      (∏ i, (1 + A i i) - 1 - ∑ i, A i i) + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
      Equiv.Perm.sign σ • ∏ i, (1 + A) (σ i) i := by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (m : ℝ) ^ 2 * 2 ^ m * a ^ 2 + m.factorial * 2 ^ m * a ^ 2 := add_le_add hdiag hsum
    _ = _ := by ring

/-- **Uniform remainder for the area multiplier.** For each dimension `m` and bound `K` there are
`s₀ > 0` and `C` such that for every finite-dimensional real inner product space `E`, subspace `S`
with orthonormal basis `e : Fin m → S`, and linear `B` with `‖B x‖ ≤ K ‖x‖`, the area multiplier
`J(s) = normDet ((1 + s • B) ∘ S.subtype)` satisfies, for `|s| ≤ s₀`,
`|J(s) - 1| ≤ C |s|` and `|J(s) - 1 - s ∑ᵢ ⟪eᵢ, B eᵢ⟫| ≤ C s²`.

The quantifier order is the point: `s₀` and `C` are chosen before `E`, `S`, `e`, `B`. The bound
`K` enters through the entries of the Gram matrix (`|Mᵢⱼ| ≤ 2|K|`, `|Nᵢⱼ| ≤ K²`), the basis
`e` through orthonormality (`G(0) = I`), and `J ≥ 0` in the square-root step. Explicitly
`s₀ = 1 / (2|K| + K² + 1)`. -/
theorem normDet_remainder : ∀ (m : ℕ) (K : ℝ), ∃ s₀ > (0 : ℝ), ∃ C : ℝ,
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (e : OrthonormalBasis (Fin m) ℝ S) (B : E →ₗ[ℝ] E),
    (∀ x : E, ‖B x‖ ≤ K * ‖x‖) → ∀ s : ℝ, |s| ≤ s₀ →
      |LinearMap.normDet ((1 + s • B) ∘ₗ S.subtype) - 1| ≤ C * |s| ∧
      |LinearMap.normDet ((1 + s • B) ∘ₗ S.subtype) - 1
          - s * ∑ i, inner ℝ (e i : E) (B (e i))| ≤ C * s ^ 2 := by
  intro m K
  set L : ℝ := 2 * |K| + K ^ 2 + 1 with hLdef
  have hL : 0 < L := by positivity
  set R : ℝ := (m.factorial + m ^ 2) * 2 ^ m * L ^ 2 + m * K ^ 2 with hRdef
  set Q : ℝ := R + 2 * m * |K| with hQdef
  have hR0 : 0 ≤ R := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨1 / L, by positivity, Q + Q ^ 2 + R, ?_⟩
  intro E _ _ _ S e B hB s hs
  classical
  have hK0 := abs_nonneg K
  have hL1 : 1 ≤ L := by nlinarith [sq_nonneg K]
  have hsL : |s| * L ≤ 1 := by rwa [le_div_iff₀ hL] at hs
  have hs0 := abs_nonneg s
  have hs1 : |s| ≤ 1 := by nlinarith
  have hBn : ∀ x, ‖B x‖ ≤ |K| * ‖x‖ := fun x =>
    (hB x).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg x))
  have he1 : ∀ i, ‖(e i : E)‖ = 1 := fun i => by
    exact e.orthonormal.1 i
  have hBe : ∀ i, ‖B (e i)‖ ≤ |K| := fun i => by simpa [he1 i] using hBn (e i)
  set M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    inner ℝ (e i : E) (B (e j)) + inner ℝ (B (e i)) (e j : E) with hM
  set N : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => inner ℝ (B (e i)) (B (e j)) with hN
  set A : Matrix (Fin m) (Fin m) ℝ := s • M + s ^ 2 • N with hA
  set J := LinearMap.normDet ((1 + s • B) ∘ₗ S.subtype) with hJ
  set d := ∑ i, inner ℝ (e i : E) (B (e i)) with hd
  have hgram : J ^ 2 = (1 + A).det := by
    have h := LinearMap.normDet_sq_eq_det_gram (𝕜 := ℝ) ((1 + s • B) ∘ₗ S.subtype) e
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    rw [hJ, h]
    congr 1
    ext i j
    have he := e.inner_eq_ite i j
    simp only [Submodule.coe_inner] at he
    simp [Matrix.gram_apply, hA, hM, hN, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, he, Matrix.one_apply]
    split_ifs <;> ring
  have hMb : ∀ i j, |M i j| ≤ 2 * |K| := by
    intro i j
    have h1 := abs_real_inner_le_norm (e i : E) (B (e j))
    have h2 := abs_real_inner_le_norm (B (e i)) (e j : E)
    have h3 := abs_add_le (inner ℝ (e i : E) (B (e j))) (inner ℝ (B (e i)) (e j : E))
    simp only [hM, Matrix.of_apply]
    rw [he1] at h1 h2
    linarith [hBe i, hBe j]
  have hNb : ∀ i j, |N i j| ≤ K ^ 2 := by
    intro i j
    have h1 := abs_real_inner_le_norm (B (e i)) (B (e j))
    simp only [hN, Matrix.of_apply]
    calc _ ≤ _ := h1
      _ ≤ |K| * |K| := mul_le_mul (hBe i) (hBe j) (norm_nonneg _) hK0
      _ = K ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
  have hAb : ∀ i j, |A i j| ≤ |s| * L := by
    intro i j
    simp only [hA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 := abs_add_le (s * M i j) (s ^ 2 * N i j)
    rw [abs_mul, abs_mul, abs_pow] at h1
    have h2 : |s| * |M i j| ≤ |s| * (2 * |K|) := mul_le_mul_of_nonneg_left (hMb i j) hs0
    have h3 : |s| ^ 2 * |N i j| ≤ |s| ^ 2 * K ^ 2 :=
      mul_le_mul_of_nonneg_left (hNb i j) (sq_nonneg _)
    have h4 : |s| ^ 2 * K ^ 2 ≤ |s| * K ^ 2 := by
      have : |s| ^ 2 ≤ |s| := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    rw [hLdef]; nlinarith
  have hdet := abs_det_one_add_sub_le A (mul_nonneg hs0 hL.le) hsL hAb
  have htrM : M.trace = 2 * d := by
    simp only [Matrix.trace, hM, hd, real_inner_comm, Matrix.diag_apply, Matrix.of_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (two_mul _).symm
  have htrN : |N.trace| ≤ m * K ^ 2 := by
    calc |N.trace| ≤ ∑ i, |N i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, K ^ 2 := Finset.sum_le_sum fun i _ => hNb i i
      _ = m * K ^ 2 := by simp
  have hdb : |d| ≤ m * |K| := by
    calc |d| ≤ ∑ i, |inner ℝ (e i : E) (B (e i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, |K| := Finset.sum_le_sum fun i _ => by
          have := abs_real_inner_le_norm (e i : E) (B (e i))
          rw [he1, one_mul] at this
          exact this.trans (hBe i)
      _ = m * |K| := by simp
  have htrA : A.trace = s * (2 * d) + s ^ 2 * N.trace := by
    rw [hA, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrM, smul_eq_mul, smul_eq_mul]
  -- `|J² - 1 - 2 s d| ≤ R s²`.
  have hp2 : |J ^ 2 - 1 - s * (2 * d)| ≤ R * s ^ 2 := by
    rw [hgram]
    have e1 : (1 + A).det - 1 - s * (2 * d) = ((1 + A).det - 1 - A.trace) + s ^ 2 * N.trace := by
      rw [htrA]; ring
    rw [e1]
    have h5 : |s ^ 2 * N.trace| ≤ s ^ 2 * (m * K ^ 2) := by
      rw [abs_mul, abs_pow, sq_abs]; exact mul_le_mul_of_nonneg_left htrN (sq_nonneg _)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (m.factorial + m ^ 2) * 2 ^ m * (|s| * L) ^ 2 + s ^ 2 * (m * K ^ 2) := add_le_add hdet h5
      _ = R * s ^ 2 := by rw [hRdef, mul_pow, sq_abs]; ring
  have hp1 : |J ^ 2 - 1| ≤ Q * |s| := by
    have e1 : J ^ 2 - 1 = (J ^ 2 - 1 - s * (2 * d)) + s * (2 * d) := by ring
    have h6 : |s * (2 * d)| ≤ |s| * (2 * (m * |K|)) := by
      rw [abs_mul, abs_mul, abs_two]; gcongr
    have h7 : R * s ^ 2 ≤ R * |s| := by
      apply mul_le_mul_of_nonneg_left _ hR0; rw [← sq_abs]; nlinarith
    rw [e1]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ R * |s| + |s| * (2 * (m * |K|)) := add_le_add (hp2.trans h7) h6
      _ = Q * |s| := by rw [hQdef]; ring
  have hJ0 : 0 ≤ J := LinearMap.normDet_nonneg _
  have hJ1 : |J - 1| ≤ Q * |s| := by
    have : |J ^ 2 - 1| = |J - 1| * (J + 1) := by
      rw [show J ^ 2 - 1 = (J - 1) * (J + 1) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ J + 1)]
    have h8 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ J + 1 by linarith) (abs_nonneg (J - 1))
    rw [mul_one] at h8
    linarith
  constructor
  · have := mul_nonneg (sq_nonneg Q) hs0
    have := mul_nonneg hR0 hs0
    rw [add_mul, add_mul]
    linarith
  · have e2 : J - 1 - s * d = (J ^ 2 - 1 - s * (2 * d)) / 2 - (J - 1) ^ 2 / 2 := by ring
    rw [e2]
    have h9 : (J - 1) ^ 2 ≤ Q ^ 2 * s ^ 2 := by
      rw [← sq_abs, ← sq_abs s, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hJ1 2
    have h10 := abs_sub ((J ^ 2 - 1 - s * (2 * d)) / 2) ((J - 1) ^ 2 / 2)
    rw [abs_div, abs_div, abs_two, abs_of_nonneg (sq_nonneg (J - 1))] at h10
    have := mul_nonneg hQ0 (sq_nonneg s)
    have := mul_nonneg hR0 (sq_nonneg s)
    have := mul_nonneg (sq_nonneg Q) (sq_nonneg s)
    rw [add_mul, add_mul]
    linarith

end RicciFlow.MeasureTheory.AreaMultiplier
