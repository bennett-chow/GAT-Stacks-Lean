/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The spin lift of a rotation in two orthogonal planes

Source: Differential Geometry Stacks Project, Donaldson's theorem, page
`gauge-theory/donaldson/spinors.html`, sections `#quaternion`, `#cover`, `#planes`
and `#parity`.

Identify `ℝ⁴` with the quaternions `ℍ = Quaternion ℝ`, with basis `1, i, j, k` and
`i * j = k`. A pair `(a, b)` of unit quaternions acts on `ℍ` by `v ↦ a * v * b̄`, where
`b̄ = star b` is the quaternion conjugate. We prove:

* the action preserves the squared norm `Quaternion.normSq`, is compatible with
  multiplication of pairs, has the inverse given by the conjugate pair, and does not
  change when both quaternions change sign (`normSq_act`, `act_mul`, `act_star_act`,
  `act_neg_neg`);
* a pair with `|a| = 1` acts as the identity exactly when it is `(1, 1)` or
  `(-1, -1)` (`act_eq_self_iff`), so the kernel of the action is `{±(1, 1)}`;
* with `e(x) = cos x + (sin x) i`, the pair `a = e((θ + φ)/2)`, `b = e((φ - θ)/2)`
  acts by the rotation through `θ` in the `(1, i)`-plane and through `φ` in the
  `(j, k)`-plane (`act_lift`);
* replacing `(θ, φ)` by `(θ + 2πm, φ + 2πl)` multiplies `a` by `(-1)^(m + l)` and `b`
  by `(-1)^(l - m)`, and these two signs agree (`lift_add_two_pi_mul`,
  `neg_one_zpow_add_eq_sub`). Thus a full turn in one plane changes the sign of the lift
  (`lift_add_two_pi_left`), while a full turn in both planes restores it
  (`lift_add_two_pi_both`), although the rotation itself is unchanged in both cases
  (`planeRotation_add_two_pi`);
* the parity step: a real skew-symmetric matrix of odd size has determinant zero
  (`det_eq_zero_of_transpose_eq_neg`).

Not proved here: that the action lands in `SO(4)` (orientation), that it is onto
`SO(4)`, and the topological statements about the double cover `Spin(4) → SO(4)` and
continuous lifts of paths. The lift formulas above are the algebraic input for those.
-/

noncomputable section

namespace RicciFlow.Gauge.SpinPlaneLift

open Quaternion

/-- The action of a pair `(a, b)` of quaternions on `ℍ = ℝ⁴`: `v ↦ a * v * b̄`, with
`b̄ = star b` the quaternion conjugate. For unit `a, b` it is a rotation of `ℝ⁴`. -/
def act (a b v : Quaternion ℝ) : Quaternion ℝ := a * v * star b

/-- The unit quaternion `e(x) = cos x + (sin x) i` in the complex line spanned by `1, i`. -/
def expI (x : ℝ) : Quaternion ℝ := ⟨Real.cos x, Real.sin x, 0, 0⟩

/-- Left factor of the lift of the rotation by `θ` in the `(1, i)`-plane and by `φ` in the
`(j, k)`-plane: `a = e((θ + φ)/2)`. -/
def liftLeft (θ φ : ℝ) : Quaternion ℝ := expI ((θ + φ) / 2)

/-- Right factor of the same lift: `b = e((φ - θ)/2)`. -/
def liftRight (θ φ : ℝ) : Quaternion ℝ := expI ((φ - θ) / 2)

/-- The rotation of `ℍ = ℝ⁴` through the angle `θ` in the `(1, i)`-plane and through `φ`
in the `(j, k)`-plane, written in the coordinates `v = x + y i + z j + w k`. -/
def planeRotation (θ φ : ℝ) (v : Quaternion ℝ) : Quaternion ℝ :=
  ⟨v.re * Real.cos θ - v.imI * Real.sin θ, v.re * Real.sin θ + v.imI * Real.cos θ,
    v.imJ * Real.cos φ - v.imK * Real.sin φ, v.imJ * Real.sin φ + v.imK * Real.cos φ⟩

@[simp] private lemma re_expI (x : ℝ) : (expI x).re = Real.cos x := rfl
@[simp] private lemma imI_expI (x : ℝ) : (expI x).imI = Real.sin x := rfl
@[simp] private lemma imJ_expI (x : ℝ) : (expI x).imJ = 0 := rfl
@[simp] private lemma imK_expI (x : ℝ) : (expI x).imK = 0 := rfl

/-- `e(x)` is a unit quaternion: `normSq (e x) = cos² x + sin² x = 1`. -/
theorem normSq_expI (x : ℝ) : Quaternion.normSq (expI x) = 1 := by
  rw [Quaternion.normSq_def']
  simp only [re_expI, imI_expI, imJ_expI, imK_expI]
  rw [Real.cos_sq_add_sin_sq x]
  ring

/-- `e(x + y) = e(x) e(y)`: the addition formulas for cosine and sine. -/
theorem expI_add (x y : ℝ) : expI (x + y) = expI x * expI y := by
  ext <;> simp only [re_expI, imI_expI, imJ_expI, imK_expI, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Real.cos_add,
    Real.sin_add] <;> ring

/-- A half turn changes the sign: `e(x + nπ) = (-1)^n e(x)` for every integer `n`. -/
theorem expI_add_int_mul_pi (x : ℝ) (n : ℤ) :
    expI (x + n * Real.pi) = ((-1 : ℝ) ^ n) • expI x := by
  ext <;> simp [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]

/-- For unit quaternions `a, b` the map `v ↦ a v b̄` preserves the squared norm, since
`normSq` is multiplicative and `normSq b̄ = normSq b`. Both hypotheses are used. -/
theorem normSq_act {a b : Quaternion ℝ} (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) (v : Quaternion ℝ) :
    Quaternion.normSq (act a b v) = Quaternion.normSq v := by
  rw [act, map_mul, map_mul, Quaternion.normSq_star, ha, hb, one_mul, mul_one]

/-- The action is compatible with multiplication of pairs:
`(a₁a₂) v (b₁b₂)‾ = a₁ (a₂ v b̄₂) b̄₁`, because `(b₁b₂)‾ = b̄₂ b̄₁`. No unit hypothesis
is needed. -/
theorem act_mul (a₁ a₂ b₁ b₂ v : Quaternion ℝ) :
    act (a₁ * a₂) (b₁ * b₂) v = act a₁ b₁ (act a₂ b₂ v) := by
  simp only [act, star_mul, mul_assoc]

/-- For unit `a, b` the conjugate pair `(ā, b̄)` acts as the two-sided inverse, since
`ā a = a ā = 1` and `b̄ b = b b̄ = 1`. -/
theorem act_star_act {a b : Quaternion ℝ} (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) (v : Quaternion ℝ) :
    act (star a) (star b) (act a b v) = v ∧ act a b (act (star a) (star b) v) = v := by
  have h1 : star a * a = 1 := by rw [Quaternion.star_mul_self, ha, Quaternion.coe_one]
  have h2 : a * star a = 1 := by rw [Quaternion.self_mul_star, ha, Quaternion.coe_one]
  have h3 : star b * b = 1 := by rw [Quaternion.star_mul_self, hb, Quaternion.coe_one]
  have h4 : b * star b = 1 := by rw [Quaternion.self_mul_star, hb, Quaternion.coe_one]
  constructor
  · calc act (star a) (star b) (act a b v) = (star a * a) * v * (star b * b) := by
          simp only [act, star_star, mul_assoc]
      _ = v := by rw [h1, h3, one_mul, mul_one]
  · calc act a b (act (star a) (star b) v) = (a * star a) * v * (b * star b) := by
          simp only [act, star_star, mul_assoc]
      _ = v := by rw [h2, h4, one_mul, mul_one]

/-- The pairs `(a, b)` and `(-a, -b)` act in the same way. -/
theorem act_neg_neg (a b v : Quaternion ℝ) : act (-a) (-b) v = act a b v := by
  simp only [act, star_neg, neg_mul, mul_neg, neg_neg]

/-- The kernel of the action. If `|a| = 1`, then `(a, b)` fixes every quaternion exactly
when `(a, b) = (1, 1)` or `(a, b) = (-1, -1)`.

Proof of the forward direction: `v = 1` gives `a b̄ = 1`, so `b̄ = ā (a b̄) = ā` by
`ā a = 1`, i.e. `b = a`. Then `a v ā = v` gives `a v = v a` for all `v`; taking `v = i`
and `v = j` kills the imaginary parts of `a`, and `normSq a = 1` gives `a = ±1`. The
hypothesis on `b` is not needed: it follows from `b = a`. -/
theorem act_eq_self_iff {a : Quaternion ℝ} (ha : Quaternion.normSq a = 1) (b : Quaternion ℝ) :
    (∀ v : Quaternion ℝ, act a b v = v) ↔ a = 1 ∧ b = 1 ∨ a = -1 ∧ b = -1 := by
  constructor
  · intro h
    have h1 : star a * a = 1 := by rw [Quaternion.star_mul_self, ha, Quaternion.coe_one]
    have hab : a * star b = 1 := by simpa [act] using h 1
    have hb : star b = star a := by
      calc star b = (star a * a) * star b := by rw [h1, one_mul]
        _ = star a := by rw [mul_assoc, hab, mul_one]
    have hba : b = a := by simpa using congrArg star hb
    subst hba
    have hcomm : ∀ v : Quaternion ℝ, b * v = v * b := by
      intro v
      calc b * v = (b * v * star b) * b := by rw [mul_assoc (b * v), h1, mul_one]
        _ = v * b := by rw [← act, h v]
    have hI := hcomm ⟨0, 1, 0, 0⟩
    have hJ := hcomm ⟨0, 0, 1, 0⟩
    have hJi := congrArg (fun q : Quaternion ℝ ↦ q.imJ) hI
    have hKi := congrArg (fun q : Quaternion ℝ ↦ q.imK) hI
    have hKj := congrArg (fun q : Quaternion ℝ ↦ q.imK) hJ
    simp only [Quaternion.imJ_mul, Quaternion.imK_mul] at hJi hKi hKj
    have hk : b.imK = 0 := by linarith
    have hj : b.imJ = 0 := by linarith
    have hi : b.imI = 0 := by linarith
    rw [Quaternion.normSq_def', hi, hj, hk] at ha
    have hre : (b.re - 1) * (b.re + 1) = 0 := by linear_combination ha
    rcases mul_eq_zero.1 hre with hr | hr
    · have hb1 : b = 1 := by ext <;> simp [hi, hj, hk]; linarith
      exact Or.inl ⟨hb1, hb1⟩
    · have hb1 : b = -1 := by ext <;> simp [hi, hj, hk]; linarith
      exact Or.inr ⟨hb1, hb1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) v <;> simp [act]

/-- The pair `(e α, e β)` acts by the rotation through `α - β` in the `(1, i)`-plane and
through `α + β` in the `(j, k)`-plane. On `span{1, i}` the factors commute and give
`e(α) e(-β) = e(α - β)`; on `span{j, k}` one uses `j b̄ = b j`, giving `e(α) e(β)`. -/
private theorem act_expI (α β : ℝ) (v : Quaternion ℝ) :
    act (expI α) (expI β) v = planeRotation (α - β) (α + β) v := by
  ext <;> simp only [act, planeRotation, re_expI, imI_expI, imJ_expI, imK_expI,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add] <;> ring

/-- The explicit spin lift: `a = e((θ + φ)/2)`, `b = e((φ - θ)/2)` act on `ℝ⁴ = ℍ` by the
rotation through `θ` in the `(1, i)`-plane and through `φ` in the `(j, k)`-plane, since
`(θ + φ)/2 - (φ - θ)/2 = θ` and `(θ + φ)/2 + (φ - θ)/2 = φ`. -/
theorem act_lift (θ φ : ℝ) (v : Quaternion ℝ) :
    act (liftLeft θ φ) (liftRight θ φ) v = planeRotation θ φ v := by
  rw [liftLeft, liftRight, act_expI]
  congr 1 <;> ring

/-- A full turn in the `(1, i)`-plane does not change the rotation. -/
theorem planeRotation_add_two_pi (θ φ : ℝ) :
    planeRotation (θ + 2 * Real.pi) φ = planeRotation θ φ := by
  funext v
  rw [planeRotation, planeRotation, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Sign bookkeeping for the lift. Adding `2πm` to `θ` and `2πl` to `φ` adds `(m + l)π`
to `(θ + φ)/2` and `(l - m)π` to `(φ - θ)/2`, so by `e(x + nπ) = (-1)^n e(x)` the lift
`(a, b)` becomes `((-1)^(m + l) a, (-1)^(l - m) b)`. -/
theorem lift_add_two_pi_mul (θ φ : ℝ) (m l : ℤ) :
    liftLeft (θ + 2 * Real.pi * m) (φ + 2 * Real.pi * l) =
        ((-1 : ℝ) ^ (m + l)) • liftLeft θ φ ∧
      liftRight (θ + 2 * Real.pi * m) (φ + 2 * Real.pi * l) =
        ((-1 : ℝ) ^ (l - m)) • liftRight θ φ := by
  constructor
  · rw [liftLeft, liftLeft, ← expI_add_int_mul_pi]
    congr 1
    push_cast
    ring
  · rw [liftRight, liftRight, ← expI_add_int_mul_pi]
    congr 1
    push_cast
    ring

/-- The two signs in `lift_add_two_pi_mul` agree: `m + l` and `l - m` differ by `2m`. -/
theorem neg_one_zpow_add_eq_sub (m l : ℤ) : (-1 : ℝ) ^ (m + l) = (-1 : ℝ) ^ (l - m) := by
  rw [show m + l = (l - m) + 2 * m by ring, zpow_add₀ (by norm_num), zpow_mul]
  norm_num

/-- A full turn in the `(1, i)`-plane alone changes the lift `(a, b)` to `(-a, -b)`, the
other preimage of the same rotation (`planeRotation_add_two_pi`). -/
theorem lift_add_two_pi_left (θ φ : ℝ) :
    liftLeft (θ + 2 * Real.pi) φ = -liftLeft θ φ ∧
      liftRight (θ + 2 * Real.pi) φ = -liftRight θ φ := by
  have h := lift_add_two_pi_mul θ φ 1 0
  simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero,
    zero_sub, zpow_one, zpow_neg, inv_neg, inv_one, neg_one_smul] at h
  exact h

/-- A full turn in both planes restores the lift `(a, b)`. -/
theorem lift_add_two_pi_both (θ φ : ℝ) :
    liftLeft (θ + 2 * Real.pi) (φ + 2 * Real.pi) = liftLeft θ φ ∧
      liftRight (θ + 2 * Real.pi) (φ + 2 * Real.pi) = liftRight θ φ := by
  have h := lift_add_two_pi_mul θ φ 1 1
  simp only [Int.cast_one, mul_one, sub_self, zpow_zero, one_smul] at h
  refine ⟨?_, h.2⟩
  rw [h.1, show (1 : ℤ) + 1 = 2 by norm_num, zpow_two]
  norm_num

/-- The parity step: a real skew-symmetric matrix `A` (`Aᵀ = -A`) of odd size `n` has
`det A = 0`, because `det A = det Aᵀ = det (-A) = (-1)^n det A = -det A`. The oddness of
`n` is used in the last equality; for even `n` the claim fails, e.g. for
`[[0, -1], [1, 0]]`, whose determinant is `1`. -/
theorem det_eq_zero_of_transpose_eq_neg {n : ℕ} (hn : Odd n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) : A.det = 0 := by
  have h : A.det = -A.det := by
    calc A.det = A.transpose.det := (Matrix.det_transpose A).symm
      _ = (-A).det := by rw [hA]
      _ = (-1) ^ Fintype.card (Fin n) * A.det := Matrix.det_neg A
      _ = -A.det := by rw [Fintype.card_fin, hn.neg_one_pow, neg_one_mul]
  linarith

end RicciFlow.Gauge.SpinPlaneLift

end
