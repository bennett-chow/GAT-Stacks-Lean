/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The Kähler commutators in one exterior algebra

Source: DG Stacks, `kahler-identities.html#wedge-and-contraction`,
`#both-wedge-commutators` and `#lefschetz-one-line-answer`.

Let `W = ℂⁿ ⊕ ℂⁿ` with basis `θ^j, θ̄^j` and dual basis. On the exterior algebra `Λ W`
let `e_k, f_k` be left wedge multiplication by `θ^k, θ̄^k`, and `e_k^*, f_k^*` left
contraction by the dual covectors. Put `L = i Σ_j e_j f_j` and `Λ = −i Σ_j f_j^* e_j^*`.
Then

* `e_j^* e_k + e_k e_j^* = δ_jk` and `f_j^* e_k = −e_k f_j^*`;
* `[Λ, e_k] = −i f_k^*` and `[Λ, f_k] = i e_k^*`;
* if each `∇_j` commutes with every `e_i^*` and `f_i^*`, then
  `[Λ, Σ_j e_j ∇_j] = i (−Σ_j f_j^* ∇_j)`.

The last line is the pointwise algebra behind the Kähler identity `[Λ, ∂] = i ∂̄^*`.
All the relations come from Mathlib's identity `d⌋(m ∧ x) = d(m) x − m ∧ (d⌋x)`.
The commutator `[Λ, L] = (n − p)` on `p`-forms and the identification `Λ = L^*`
are not proved here.
-/

namespace RicciFlow.Complex.KahlerCommutators

/-- The model space `W = ℂⁿ ⊕ ℂⁿ`. Its first factor carries the `(1,0)` covectors `θ^j`,
the second the `(0,1)` covectors `θ̄^j`. -/
abbrev Model (n : ℕ) : Type := (Fin n → ℂ) × (Fin n → ℂ)

/-- The basis vector `θ^k = (e_k, 0)` of `W`. -/
def theta (n : ℕ) (k : Fin n) : Model n := (Pi.single k 1, 0)
/-- The basis vector `θ̄^k = (0, e_k)` of `W`. -/
def thetaBar (n : ℕ) (k : Fin n) : Model n := (0, Pi.single k 1)
/-- The dual covector of `θ^k`: the `k`-th coordinate of the first factor.
It takes `θ^j` to `δ_jk` and every `θ̄^j` to `0`. -/
def dTheta (n : ℕ) (k : Fin n) : Module.Dual ℂ (Model n) :=
  (LinearMap.proj k).comp (LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ))
/-- The dual covector of `θ̄^k`: the `k`-th coordinate of the second factor. -/
def dThetaBar (n : ℕ) (k : Fin n) : Module.Dual ℂ (Model n) :=
  (LinearMap.proj k).comp (LinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ))

/-- `e_k`: left exterior multiplication by `θ^k`, `x ↦ θ^k ∧ x`. -/
def e (n : ℕ) (k : Fin n) : Module.End ℂ (ExteriorAlgebra ℂ (Model n)) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (theta n k))
/-- `f_k`: left exterior multiplication by `θ̄^k`, `x ↦ θ̄^k ∧ x`. -/
def f (n : ℕ) (k : Fin n) : Module.End ℂ (ExteriorAlgebra ℂ (Model n)) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (thetaBar n k))
/-- `e_k^*`: left contraction (interior product) by the dual covector of `θ^k`. -/
def eStar (n : ℕ) (k : Fin n) : Module.End ℂ (ExteriorAlgebra ℂ (Model n)) :=
  CliffordAlgebra.contractLeft (dTheta n k)
/-- `f_k^*`: left contraction by the dual covector of `θ̄^k`. -/
def fStar (n : ℕ) (k : Fin n) : Module.End ℂ (ExteriorAlgebra ℂ (Model n)) :=
  CliffordAlgebra.contractLeft (dThetaBar n k)
/-- The Lefschetz operator `L = i Σ_j e_j f_j`, wedge with `ω = i Σ_j θ^j ∧ θ̄^j`.
(Products in `Module.End` are compositions: `(a * b) x = a (b x)`.) -/
def lefschetz (n : ℕ) : Module.End ℂ (ExteriorAlgebra ℂ (Model n)) :=
  Complex.I • ∑ j, e n j * f n j
/-- The dual Lefschetz operator, defined by the formula `Λ = −i Σ_j f_j^* e_j^*`.
That it is the adjoint of `L` needs a Hermitian product on the exterior algebra,
which is not set up here. -/
def dualLefschetz (n : ℕ) : Module.End ℂ (ExteriorAlgebra ℂ (Model n)) :=
  (-Complex.I) • ∑ j, fStar n j * eStar n j

/-- Contraction by a covector `d` anticommutes with wedging by a vector `m` up to the pairing:
`d⌋(m ∧ x) + m ∧ (d⌋x) = d(m) x` (Mathlib's `CliffordAlgebra.contractLeft_ι_mul`). -/
theorem contractLeft_mul_mulLeft {n : ℕ} (d : Module.Dual ℂ (Model n)) (m : Model n) :
    (CliffordAlgebra.contractLeft d : Module.End ℂ (ExteriorAlgebra ℂ (Model n))) *
        LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ m) =
      d m • 1 -
        LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ m) * CliffordAlgebra.contractLeft d := by
  ext x
  simp [CliffordAlgebra.contractLeft_ι_mul]

/-- The pairing `θ_j^*(θ^k) = δ_jk`. -/
theorem dTheta_theta (n : ℕ) (j k : Fin n) :
    dTheta n j (theta n k) = if j = k then 1 else 0 := by
  simp [dTheta, theta, Pi.single_apply]

/-- The pairing `θ̄_j^*(θ^k) = 0`. -/
theorem dThetaBar_theta (n : ℕ) (j k : Fin n) : dThetaBar n j (theta n k) = 0 := by
  simp [dThetaBar, theta]

/-- The pairing `θ_j^*(θ̄^k) = 0`. -/
theorem dTheta_thetaBar (n : ℕ) (j k : Fin n) : dTheta n j (thetaBar n k) = 0 := by
  simp [dTheta, thetaBar]

/-- The pairing `θ̄_j^*(θ̄^k) = δ_jk`. -/
theorem dThetaBar_thetaBar (n : ℕ) (j k : Fin n) :
    dThetaBar n j (thetaBar n k) = if j = k then 1 else 0 := by
  simp [dThetaBar, thetaBar, Pi.single_apply]

/-- `e_j^* e_k = δ_jk − e_k e_j^*`. -/
theorem eStar_mul_e (n : ℕ) (j k : Fin n) :
    eStar n j * e n k = (if j = k then (1 : ℂ) else 0) • 1 - e n k * eStar n j := by
  rw [eStar, e, contractLeft_mul_mulLeft, dTheta_theta]

/-- `f_j^* f_k = δ_jk − f_k f_j^*`. -/
theorem fStar_mul_f (n : ℕ) (j k : Fin n) :
    fStar n j * f n k = (if j = k then (1 : ℂ) else 0) • 1 - f n k * fStar n j := by
  rw [fStar, f, contractLeft_mul_mulLeft, dThetaBar_thetaBar]

/-- The canonical anticommutation relation `e_j^* e_k + e_k e_j^* = δ_jk · id`. -/
theorem eStar_mul_e_add_e_mul_eStar (n : ℕ) (j k : Fin n) :
    eStar n j * e n k + e n k * eStar n j = if j = k then 1 else 0 := by
  rw [eStar_mul_e, sub_add_cancel]
  split_ifs <;> simp

/-- Mixed anticommutation `f_j^* e_k = −e_k f_j^*`, since `θ̄_j^*(θ^k) = 0`. -/
theorem fStar_mul_e (n : ℕ) (j k : Fin n) : fStar n j * e n k = -(e n k * fStar n j) := by
  rw [fStar, e, contractLeft_mul_mulLeft, dThetaBar_theta, zero_smul, zero_sub]

/-- Mixed anticommutation `e_j^* f_k = −f_k e_j^*`, since `θ_j^*(θ̄^k) = 0`. -/
theorem eStar_mul_f (n : ℕ) (j k : Fin n) : eStar n j * f n k = -(f n k * eStar n j) := by
  rw [eStar, f, contractLeft_mul_mulLeft, dTheta_thetaBar, zero_smul, zero_sub]

section Abstract

variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- One summand of `[Λ, e_k]`: in any `ℂ`-algebra, the relations
`E_j^* E_k = δ_jk − E_k E_j^*` and `F_j^* E_k = −E_k F_j^*` give
`[F_j^* E_j^*, E_k] = δ_jk F_j^*`. -/
theorem term_comm_e (E Es Fs : ι → A) (j k : ι)
    (h1 : Es j * E k = (if j = k then (1 : ℂ) else 0) • 1 - E k * Es j)
    (h2 : Fs j * E k = -(E k * Fs j)) :
    Fs j * Es j * E k - E k * (Fs j * Es j) = (if j = k then (1 : ℂ) else 0) • Fs j := by
  rw [mul_assoc, h1, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, h2, neg_mul, sub_neg_eq_add,
    mul_assoc, add_sub_cancel_right]

omit [Fintype ι] in
/-- One summand of `[Λ, f_k]`: the relations `E_j^* F_k = −F_k E_j^*` and
`F_j^* F_k = δ_jk − F_k F_j^*` give `[F_j^* E_j^*, F_k] = −δ_jk E_j^*`. -/
theorem term_comm_f (F Es Fs : ι → A) (j k : ι)
    (h3 : Es j * F k = -(F k * Es j))
    (h4 : Fs j * F k = (if j = k then (1 : ℂ) else 0) • 1 - F k * Fs j) :
    Fs j * Es j * F k - F k * (Fs j * Es j) = -((if j = k then (1 : ℂ) else 0) • Es j) := by
  rw [mul_assoc, h3, mul_neg, ← mul_assoc, h4, sub_mul, smul_mul_assoc, one_mul, neg_sub,
    mul_assoc, sub_sub_cancel_left]

omit [DecidableEq ι] in
/-- The commutator with `c Σ_j F_j^* E_j^*` is `c` times the sum of the commutators. -/
theorem smul_sum_commutator (Es Fs : ι → A) (c : ℂ) (X : A) :
    (c • ∑ j, Fs j * Es j) * X - X * (c • ∑ j, Fs j * Es j) =
      c • ∑ j, (Fs j * Es j * X - X * (Fs j * Es j)) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

/-- `[Λ, E_k] = −i F_k^*` for `Λ = −i Σ_j F_j^* E_j^*`, from the two relations of
`term_comm_e`; only the term `j = k` survives. -/
theorem abstract_comm_e (E Es Fs : ι → A) (k : ι)
    (h1 : ∀ j, Es j * E k = (if j = k then (1 : ℂ) else 0) • 1 - E k * Es j)
    (h2 : ∀ j, Fs j * E k = -(E k * Fs j)) :
    ((-Complex.I) • ∑ j, Fs j * Es j) * E k - E k * ((-Complex.I) • ∑ j, Fs j * Es j) =
      -(Complex.I • Fs k) := by
  rw [smul_sum_commutator]
  simp_rw [term_comm_e E Es Fs _ k (h1 _) (h2 _), ite_smul, one_smul, zero_smul]
  simp

/-- `[Λ, F_k] = i E_k^*` for `Λ = −i Σ_j F_j^* E_j^*`, from the two relations of
`term_comm_f`. -/
theorem abstract_comm_f (F Es Fs : ι → A) (k : ι)
    (h3 : ∀ j, Es j * F k = -(F k * Es j))
    (h4 : ∀ j, Fs j * F k = (if j = k then (1 : ℂ) else 0) • 1 - F k * Fs j) :
    ((-Complex.I) • ∑ j, Fs j * Es j) * F k - F k * ((-Complex.I) • ∑ j, Fs j * Es j) =
      Complex.I • Es k := by
  rw [smul_sum_commutator]
  simp_rw [term_comm_f F Es Fs _ k (h3 _) (h4 _), ite_smul, one_smul, zero_smul]
  simp

omit [DecidableEq ι] in
/-- If `[Λ, E_k] = −i F_k^*` for every `k` and each `N_j` commutes with `Λ`, then
`[Λ, Σ_j E_j N_j] = i (−Σ_j F_j^* N_j)`, by the Leibniz rule for commutators. -/
theorem abstract_comm_sum (Lam : A) (E N Fs : ι → A)
    (hc : ∀ k, Lam * E k - E k * Lam = -(Complex.I • Fs k)) (hN : ∀ j, Commute (N j) Lam) :
    Lam * (∑ j, E j * N j) - (∑ j, E j * N j) * Lam = Complex.I • -(∑ j, Fs j * N j) := by
  have key : ∀ j, Lam * (E j * N j) - E j * N j * Lam = -(Complex.I • (Fs j * N j)) := by
    intro j
    rw [mul_assoc (E j), (hN j).eq, ← mul_assoc, ← mul_assoc, ← sub_mul, hc, neg_mul,
      smul_mul_assoc]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [key]
  rw [Finset.sum_neg_distrib, ← Finset.smul_sum, smul_neg]

end Abstract

/-- **Kähler commutator.** `[Λ, e_k] = −i f_k^*` on the exterior algebra
of `ℂⁿ ⊕ ℂⁿ`. -/
theorem dualLefschetz_comm_e (n : ℕ) (k : Fin n) :
    dualLefschetz n * e n k - e n k * dualLefschetz n = -(Complex.I • fStar n k) :=
  abstract_comm_e (e n) (eStar n) (fStar n) k (fun j => eStar_mul_e n j k)
    (fun j => fStar_mul_e n j k)

/-- **Kähler commutator.** `[Λ, f_k] = i e_k^*` on the exterior algebra
of `ℂⁿ ⊕ ℂⁿ`. -/
theorem dualLefschetz_comm_f (n : ℕ) (k : Fin n) :
    dualLefschetz n * f n k - f n k * dualLefschetz n = Complex.I • eStar n k :=
  abstract_comm_f (f n) (eStar n) (fStar n) k (fun j => eStar_mul_f n j k)
    (fun j => fStar_mul_f n j k)

/-- **Pointwise Kähler identity.** If each operator `∇_j` commutes with every contraction
`e_i^*` and `f_i^*` (as covariant derivatives do in a parallel frame), then
`[Λ, Σ_j e_j ∇_j] = i (−Σ_j f_j^* ∇_j)`. The hypotheses are used only to make
`∇_j` commute with `Λ`. -/
theorem dualLefschetz_comm_sum_e_mul (n : ℕ)
    (nabla : Fin n → Module.End ℂ (ExteriorAlgebra ℂ (Model n)))
    (hE : ∀ i j, Commute (nabla i) (eStar n j)) (hF : ∀ i j, Commute (nabla i) (fStar n j)) :
    dualLefschetz n * (∑ j, e n j * nabla j) - (∑ j, e n j * nabla j) * dualLefschetz n =
      Complex.I • -(∑ j, fStar n j * nabla j) :=
  abstract_comm_sum (dualLefschetz n) (e n) nabla (fStar n) (dualLefschetz_comm_e n) fun i =>
    ((Commute.sum_right _ _ _ fun j _ => (hF i j).mul_right (hE i j))).smul_right _

end RicciFlow.Complex.KahlerCommutators
