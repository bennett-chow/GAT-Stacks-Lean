/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.KahlerCommutators
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-! # The Lefschetz commutator `[Λ, L] = n − p`

Source: DG Stacks, `complex-geometry/kahler-geometry/kahler-identities.html`
(`#both-wedge-commutators`, `#lefschetz-one-line-answer`).

We work in the exterior algebra `Λ W` of `W = ℂⁿ ⊕ ℂⁿ`, with the operators of
`RicciFlow.Complex.KahlerCommutators`: `e_j, f_j` are left wedge multiplication by `θ^j, θ̄^j`,
`e_j^*, f_j^*` are left contraction by the dual covectors, `L = i Σ_j e_j f_j` and
`Λ = −i Σ_j f_j^* e_j^*`.

* **Operator form.** `[Λ, L] = ΛL − LΛ = Σ_j (1 − e_j e_j^* − f_j f_j^*)`.
  By the Leibniz rule `[Λ, e_k f_k] = [Λ, e_k] f_k + e_k [Λ, f_k]`, and the two commutators
  `[Λ, e_k] = −i f_k^*`, `[Λ, f_k] = i e_k^*` give `[Λ, e_k f_k] = −i (f_k^* f_k − e_k e_k^*)`.
  The anticommutation relation `f_k^* f_k = 1 − f_k f_k^*` and the factor `i · (−i) = 1`
  finish the computation.
* **Number operator.** `N = Σ_j (e_j e_j^* + f_j f_j^*)` acts as multiplication by `p` on the
  degree-`p` part `⋀^p W`, because `N(v ∧ x) = v ∧ x + v ∧ N x` for every vector `v`.
* **Degree form.** Hence `[Λ, L] = (n − p) · id` on `⋀^p W`.

The identification `Λ = L^*` needs a Hermitian product on the exterior algebra and is not
proved here.
-/

namespace RicciFlow.Complex.KahlerLefschetz

open RicciFlow.Complex.KahlerCommutators

section Abstract

variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι]

/-- In any `ℂ`-algebra: if `[Λ, E] = −i F^*`, `[Λ, F] = i E^*` and `F^* F = 1 − F F^*`, then
`[Λ, E F] = −i (1 − E E^* − F F^*)`, by the Leibniz rule
`[Λ, E F] = [Λ, E] F + E [Λ, F]`. -/
theorem abstract_comm_mul (Lam E F Es Fs : A) (hE : Lam * E - E * Lam = -(Complex.I • Fs))
    (hF : Lam * F - F * Lam = Complex.I • Es) (hFF : Fs * F = 1 - F * Fs) :
    Lam * (E * F) - E * F * Lam = (-Complex.I) • (1 - E * Es - F * Fs) := by
  calc Lam * (E * F) - E * F * Lam = (Lam * E - E * Lam) * F + E * (Lam * F - F * Lam) := by
        noncomm_ring
    _ = (-Complex.I) • (1 - E * Es - F * Fs) := by
      rw [hE, hF, neg_mul, smul_mul_assoc, hFF, mul_smul_comm]
      module

/-- In any `ℂ`-algebra: if `[Λ, E_k F_k] = −i (1 − E_k E_k^* − F_k F_k^*)` for each `k`, then
`[Λ, i Σ_k E_k F_k] = Σ_k (1 − E_k E_k^* − F_k F_k^*)`, since `i · (−i) = 1`. -/
theorem abstract_comm_lefschetz (Lam : A) (E F Es Fs : ι → A)
    (h : ∀ k, Lam * (E k * F k) - E k * F k * Lam =
      (-Complex.I) • (1 - E k * Es k - F k * Fs k)) :
    Lam * (Complex.I • ∑ j, E j * F j) - (Complex.I • ∑ j, E j * F j) * Lam =
      ∑ j, (1 - E j * Es j - F j * Fs j) := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  simp_rw [h]
  rw [← Finset.smul_sum, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- In any `ℂ`-algebra: if `E_j E_j^* M = c_j E_j + M E_j E_j^*`,
`F_j F_j^* M = c'_j F_j + M F_j F_j^*` and `Σ_j (c_j E_j + c'_j F_j) = M`, then
`N M = M + M N` for `N = Σ_j (E_j E_j^* + F_j F_j^*)`. -/
theorem abstract_number_mul (M : A) (E F Es Fs : ι → A) (cE cF : ι → ℂ)
    (hE : ∀ j, E j * Es j * M = cE j • E j + M * (E j * Es j))
    (hF : ∀ j, F j * Fs j * M = cF j • F j + M * (F j * Fs j))
    (hM : ∑ j, (cE j • E j + cF j • F j) = M) :
    (∑ j, (E j * Es j + F j * Fs j)) * M = M + M * ∑ j, (E j * Es j + F j * Fs j) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [add_mul, hE, hF, mul_add]
  rw [← hM, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  abel

end Abstract

/-- `[Λ, e_k f_k] = −i (1 − e_k e_k^* − f_k f_k^*)`: the Leibniz rule applied to the
commutators `[Λ, e_k] = −i f_k^*` and `[Λ, f_k] = i e_k^*`, followed by
`f_k^* f_k = 1 − f_k f_k^*`. -/
theorem dualLefschetz_comm_e_mul_f (n : ℕ) (k : Fin n) :
    dualLefschetz n * (e n k * f n k) - e n k * f n k * dualLefschetz n =
      (-Complex.I) • (1 - e n k * eStar n k - f n k * fStar n k) :=
  abstract_comm_mul _ _ _ _ _ (dualLefschetz_comm_e n k) (dualLefschetz_comm_f n k)
    (by simpa using fStar_mul_f n k k)

/-- **Lefschetz commutator, operator form.** On the exterior algebra of `ℂⁿ ⊕ ℂⁿ`,
`[Λ, L] = ΛL − LΛ = Σ_j (1 − e_j e_j^* − f_j f_j^*)`. -/
theorem dualLefschetz_comm_lefschetz (n : ℕ) :
    dualLefschetz n * lefschetz n - lefschetz n * dualLefschetz n =
      ∑ j, (1 - e n j * eStar n j - f n j * fStar n j) :=
  abstract_comm_lefschetz (dualLefschetz n) (e n) (f n) (eStar n) (fStar n)
    (dualLefschetz_comm_e_mul_f n)

/-- The number operator `N = Σ_j (e_j e_j^* + f_j f_j^*)`. Each summand `e_j e_j^*` keeps the
monomials containing `θ^j` and kills the others, so `N` counts the degree of a monomial. -/
def numberOp (n : ℕ) : Module.End ℂ (ExteriorAlgebra ℂ (Model n)) :=
  ∑ j, (e n j * eStar n j + f n j * fStar n j)

/-- Moving `v ∧ ·` past `a ∧ (d⌋·)`: `(a ∧ d⌋·)(v ∧ ·) = d(v) (a ∧ ·) + (v ∧ ·)(a ∧ d⌋·)`. -/
theorem mulLeft_contractLeft_mul_mulLeft {n : ℕ} (a v : Model n)
    (d : Module.Dual ℂ (Model n)) :
    (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ a) : Module.End ℂ (ExteriorAlgebra ℂ (Model n))) *
        CliffordAlgebra.contractLeft d * LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) =
      d v • LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ a) +
        LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) *
          (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ a) * CliffordAlgebra.contractLeft d) := by
  refine LinearMap.ext fun x => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply]
  rw [CliffordAlgebra.contractLeft_ι_mul, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) a v), neg_mul,
    sub_neg_eq_add]

/-- Every vector is the sum of its coordinates times the basis:
`v = Σ_j (θ_j^*(v) θ^j + θ̄_j^*(v) θ̄^j)`. -/
theorem sum_coord_smul_basis {n : ℕ} (v : Model n) :
    ∑ j, (dTheta n j v • theta n j + dThetaBar n j v • thetaBar n j) = v := by
  ext i <;> simp [dTheta, dThetaBar, theta, thetaBar, Prod.fst_sum, Prod.snd_sum,
    Finset.sum_apply, Pi.single_apply]

/-- Commutator of the number operator with left wedging: `[N, v ∧ ·] = v ∧ ·`, that is
`N (v ∧ ·) = (v ∧ ·) + (v ∧ ·) N`. The number operator `N` is a derivation of degree zero
(`N x = p x` on degree `p`, so it preserves each homogeneous component), while `v ∧ ·` raises
degree by one; the formula records `(p + 1) - p = 1`. -/
theorem numberOp_mul_mulLeft {n : ℕ} (v : Model n) :
    numberOp n * LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) =
      LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) +
        LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) * numberOp n := by
  have he : ∀ j, e n j * eStar n j * LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) =
      dTheta n j v • e n j + LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) * (e n j * eStar n j) :=
    fun j => mulLeft_contractLeft_mul_mulLeft (theta n j) v (dTheta n j)
  have hf : ∀ j, f n j * fStar n j * LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) =
      dThetaBar n j v • f n j +
        LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) * (f n j * fStar n j) :=
    fun j => mulLeft_contractLeft_mul_mulLeft (thetaBar n j) v (dThetaBar n j)
  have hv : ∑ j, (dTheta n j v • e n j + dThetaBar n j v • f n j) =
      LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) := by
    refine LinearMap.ext fun x => ?_
    conv_rhs => rw [← sum_coord_smul_basis v]
    simp [e, f, map_sum, Finset.sum_mul, add_mul]
  exact abstract_number_mul _ (e n) (f n) (eStar n) (fStar n) _ _ he hf hv

/-- **Number operator on `p`-forms.** If `x` lies in the degree-`p` part `⋀^p W` of the
exterior algebra, then `N x = p x`. The proof is induction on `p`, using
`N (v ∧ y) = v ∧ y + v ∧ N y` and `N 1 = 0`. -/
theorem numberOp_apply_of_mem {n p : ℕ} {x : ExteriorAlgebra ℂ (Model n)}
    (hx : x ∈ ⋀[ℂ]^p (Model n)) : numberOp n x = (p : ℂ) • x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp [numberOp, eStar, fStar, CliffordAlgebra.contractLeft_algebraMap]
  | add x y i _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | mem_mul m hm i y _ hy =>
    obtain ⟨v, rfl⟩ := hm
    have := LinearMap.congr_fun (numberOp_mul_mulLeft v) y
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.add_apply] at this
    rw [this, hy, mul_smul_comm, Nat.cast_succ, add_smul, one_smul, add_comm]

/-- **Lefschetz commutator on `p`-forms.** If `x` has degree `p` in the exterior algebra of
`ℂⁿ ⊕ ℂⁿ` (so `x` is a form of total degree `p`), then `[Λ, L] x = (n − p) x`. The operator
form gives `[Λ, L] = n − N`, and `N x = p x` on `⋀^p W`. -/
theorem dualLefschetz_comm_lefschetz_apply_of_mem (n p : ℕ)
    (x : ExteriorAlgebra ℂ (Model n)) (hx : x ∈ ⋀[ℂ]^p (Model n)) :
    (dualLefschetz n * lefschetz n - lefschetz n * dualLefschetz n) x = ((n : ℂ) - p) • x := by
  have hsum : ∑ j, (1 - e n j * eStar n j - f n j * fStar n j) = (n : ℂ) • 1 - numberOp n := by
    simp only [numberOp, sub_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [dualLefschetz_comm_lefschetz, hsum, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, numberOp_apply_of_mem hx, sub_smul]

end RicciFlow.Complex.KahlerLefschetz
