/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.KahlerLefschetz
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! # Powers of the Lefschetz operator on primitive forms

Source: DG Stacks, `complex-geometry/kahler-geometry/kahler-identities.html`
(`#lefschetz-one-line-answer`).

We work in the exterior algebra `Λ W` of `W = ℂⁿ ⊕ ℂⁿ`, with the Lefschetz operator
`L = i Σ_j e_j f_j` (wedge with `ω = i Σ_j θ^j ∧ θ̄^j`) and its formal dual
`Λ = −i Σ_j f_j^* e_j^*` from `RicciFlow.Complex.KahlerCommutators`. The input is the
commutator `[Λ, L] = (n − p) · id` on the degree-`p` part `⋀^p W`
(`RicciFlow.Complex.KahlerLefschetz`).

* **Degree.** `L` raises degree by two: it maps `⋀^p W` into `⋀^(p+2) W`, because each
  `e_j f_j` wedges with two vectors.
* **Power formula.** For `x ∈ ⋀^p W` and every `k`,
  `(Λ L^k − L^k Λ) x = k (n − p − k + 1) L^(k−1) x`.
  The Leibniz rule `[Λ, L^(k+1)] = [Λ, L^k] L + L^k [Λ, L]` applies the formula in degree
  `p + 2` to `L x`, and `k (n − p − 2 − k + 1) + (n − p) = (k + 1)(n − p − k)`.
  (For `k = 0` both sides vanish.)
* **Lefschetz injectivity on primitive forms.** Call `x ∈ ⋀^p W` primitive if `Λ x = 0`.
  Then `Λ L^(k+1) x = (k + 1)(n − p − k) L^k x`. So if `L^(k+1) x = 0` and `p + k ≠ n`, then
  `L^k x = 0`. Descending from `k + 1` to `0` shows: if `x ≠ 0` then `L^k x ≠ 0` for
  `0 ≤ k ≤ n − p`.
* **Vanishing above `n − p`.** Every form of degree `q > 2n` vanishes, since `W` has
  dimension `2n`. So `L^m x = 0` once `p + 2m > 2n`. Descending again, now through values
  `m ≥ n − p + 1` where `p + m ≠ n`, gives `L^(n−p+1) x = 0` for primitive `x`.

Primitivity is needed in the last statement: for `n = 2` the form `ω = L 1` of degree `2` has
`Λ ω = 2 ≠ 0` and `L ω = ω² ≠ 0`.
-/

namespace RicciFlow.Complex.LefschetzPowers

open RicciFlow.Complex.KahlerCommutators RicciFlow.Complex.KahlerLefschetz

/-- Left wedging by a vector raises degree by one: if `y ∈ ⋀^q W` then `v ∧ y ∈ ⋀^(q+1) W`. -/
theorem ι_mul_mem {n q : ℕ} (v : Model n) {y : ExteriorAlgebra ℂ (Model n)}
    (hy : y ∈ ⋀[ℂ]^q (Model n)) : ExteriorAlgebra.ι ℂ v * y ∈ ⋀[ℂ]^(q + 1) (Model n) := by
  change _ ∈ LinearMap.range (ExteriorAlgebra.ι ℂ (M := Model n)) ^ (q + 1)
  rw [pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) hy

/-- **`L` raises degree by two.** If `x` is a form of degree `p` in the exterior algebra of
`ℂⁿ ⊕ ℂⁿ`, then `L x = i Σ_j θ^j ∧ θ̄^j ∧ x` has degree `p + 2`. -/
theorem lefschetz_apply_mem (n p : ℕ) (x : ExteriorAlgebra ℂ (Model n))
    (hx : x ∈ ⋀[ℂ]^p (Model n)) : lefschetz n x ∈ ⋀[ℂ]^(p + 2) (Model n) := by
  rw [lefschetz, LinearMap.smul_apply, LinearMap.sum_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ι_mul_mem _ (ι_mul_mem _ hx))

/-- `L^k` maps forms of degree `p` to forms of degree `p + 2k`. -/
theorem lefschetz_pow_apply_mem (n p k : ℕ) (x : ExteriorAlgebra ℂ (Model n))
    (hx : x ∈ ⋀[ℂ]^p (Model n)) : (lefschetz n ^ k) x ∈ ⋀[ℂ]^(p + 2 * k) (Model n) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := lefschetz_apply_mem n _ _ ih
    rwa [show p + 2 * k + 2 = p + 2 * (k + 1) by ring] at this

/-- **Power formula, shifted form.** For `x` of degree `p`,
`(Λ L^(k+1) − L^(k+1) Λ) x = (k + 1)(n − p − k) L^k x`. Induction on `k`: the Leibniz rule
`[Λ, L^(k+2)] = [Λ, L^(k+1)] L + L^(k+1) [Λ, L]`, the formula in degree `p + 2` for `L x`
(which uses `lefschetz_apply_mem`) and `[Λ, L] x = (n − p) x`. -/
theorem dualLefschetz_comm_lefschetz_pow_succ_apply (n k p : ℕ)
    (x : ExteriorAlgebra ℂ (Model n)) (hx : x ∈ ⋀[ℂ]^p (Model n)) :
    (dualLefschetz n * lefschetz n ^ (k + 1) - lefschetz n ^ (k + 1) * dualLefschetz n) x =
      (((k : ℂ) + 1) * ((n : ℂ) - p - k)) • (lefschetz n ^ k) x := by
  induction k generalizing p x with
  | zero => simpa using dualLefschetz_comm_lefschetz_apply_of_mem n p x hx
  | succ k ih =>
    have hop : dualLefschetz n * lefschetz n ^ (k + 1 + 1) -
          lefschetz n ^ (k + 1 + 1) * dualLefschetz n =
        (dualLefschetz n * lefschetz n ^ (k + 1) -
            lefschetz n ^ (k + 1) * dualLefschetz n) * lefschetz n +
          lefschetz n ^ (k + 1) *
            (dualLefschetz n * lefschetz n - lefschetz n * dualLefschetz n) := by
      rw [pow_succ _ (k + 1)]
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [hop, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
      ih (p + 2) _ (lefschetz_apply_mem n p x hx),
      dualLefschetz_comm_lefschetz_apply_of_mem n p x hx, map_smul, ← Module.End.mul_apply,
      ← pow_succ, ← add_smul]
    congr 1
    push_cast
    ring

/-- **Power formula.** If `x` has degree `p` in the exterior algebra of `ℂⁿ ⊕ ℂⁿ`, then for
every `k`, `(Λ L^k − L^k Λ) x = k (n − p − k + 1) L^(k−1) x`. For `k = 0` both sides are
zero; for `k = 1` this is `[Λ, L] x = (n − p) x`. -/
theorem dualLefschetz_comm_lefschetz_pow_apply_of_mem (n p k : ℕ)
    (x : ExteriorAlgebra ℂ (Model n)) (hx : x ∈ ⋀[ℂ]^p (Model n)) :
    (dualLefschetz n * lefschetz n ^ k - lefschetz n ^ k * dualLefschetz n) x =
      ((k : ℂ) * ((n : ℂ) - p - k + 1)) • (lefschetz n ^ (k - 1)) x := by
  cases k with
  | zero => simp
  | succ k =>
    rw [dualLefschetz_comm_lefschetz_pow_succ_apply n k p x hx, Nat.add_sub_cancel]
    congr 1
    push_cast
    ring

/-- **One step of descent.** Let `x` be primitive of degree `p` (`Λ x = 0`). If
`L^(k+1) x = 0` and `p + k ≠ n`, then `L^k x = 0`: indeed
`0 = Λ L^(k+1) x − L^(k+1) Λ x = (k + 1)(n − p − k) L^k x` and the coefficient is nonzero
because `p + k ≠ n`. -/
theorem lefschetz_pow_apply_eq_zero_of_succ (n p k : ℕ) (x : ExteriorAlgebra ℂ (Model n))
    (hx : x ∈ ⋀[ℂ]^p (Model n)) (hprim : dualLefschetz n x = 0)
    (hzero : (lefschetz n ^ (k + 1)) x = 0) (hpk : p + k ≠ n) : (lefschetz n ^ k) x = 0 := by
  have hcomm := dualLefschetz_comm_lefschetz_pow_succ_apply n k p x hx
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hzero, hprim,
    map_zero, map_zero, sub_zero] at hcomm
  have hc : ((k : ℂ) + 1) * ((n : ℂ) - p - k) ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) ?_
    rw [sub_sub, sub_ne_zero]
    exact_mod_cast hpk.symm
  exact (smul_eq_zero.mp hcomm.symm).resolve_left hc

/-- **Lefschetz injectivity on primitive forms.** If `x ≠ 0` has degree `p` and is primitive
(`Λ x = 0`), then `L^k x ≠ 0` for `0 ≤ k ≤ n − p`. If `L^k x = 0` with `k ≥ 1`, one descent
step (`p + (k − 1) < n`) gives `L^(k−1) x = 0`; repeating reaches `x = 0`. -/
theorem lefschetz_pow_apply_ne_zero_of_primitive (n p k : ℕ)
    (x : ExteriorAlgebra ℂ (Model n)) (hx : x ∈ ⋀[ℂ]^p (Model n))
    (hprim : dualLefschetz n x = 0) (hx0 : x ≠ 0) (hk : k ≤ n - p) :
    (lefschetz n ^ k) x ≠ 0 := by
  induction k with
  | zero => simpa using hx0
  | succ k ih =>
    exact fun hzero =>
      ih (by omega) (lefschetz_pow_apply_eq_zero_of_succ n p k x hx hprim hzero (by omega))

/-- **Top degree.** Forms of degree `q > 2n` vanish in the exterior algebra of `ℂⁿ ⊕ ℂⁿ`,
because `W` is spanned by `2n` vectors. -/
theorem eq_zero_of_mem_of_lt (n q : ℕ) (x : ExteriorAlgebra ℂ (Model n))
    (hx : x ∈ ⋀[ℂ]^q (Model n)) (hq : 2 * n < q) : x = 0 := by
  have b := (Pi.basisFun ℂ (Fin n)).prod (Pi.basisFun ℂ (Fin n))
  have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := ℂ) (M := Model n) b
    b.span_eq q (by simp; omega)
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ⋀[ℂ]^q (Model n)) 0)

/-- **Vanishing above `n − p`.** If `x` has degree `p` and is primitive (`Λ x = 0`), then
`L^(n−p+1) x = 0`. For `m ≥ n + 1` the form `L^m x` has degree `p + 2m > 2n`, so it vanishes;
descent steps through `m ≥ n − p + 1`, where `p + m ≠ n`, bring the exponent down to
`n − p + 1`. -/
theorem lefschetz_pow_apply_eq_zero_of_primitive (n p : ℕ) (x : ExteriorAlgebra ℂ (Model n))
    (hx : x ∈ ⋀[ℂ]^p (Model n)) (hprim : dualLefschetz n x = 0) :
    (lefschetz n ^ (n - p + 1)) x = 0 := by
  have key : ∀ d m, n - p + 1 ≤ m → n + 1 ≤ m + d → (lefschetz n ^ m) x = 0 := by
    intro d
    induction d with
    | zero =>
      intro m _ hm
      exact eq_zero_of_mem_of_lt n _ _ (lefschetz_pow_apply_mem n p m x hx) (by omega)
    | succ d ih =>
      intro m hm1 hm2
      exact lefschetz_pow_apply_eq_zero_of_succ n p m x hx hprim
        (ih (m + 1) (by omega) (by omega)) (by omega)
  exact key (n + 1) _ le_rfl (by omega)

end RicciFlow.Complex.LefschetzPowers
