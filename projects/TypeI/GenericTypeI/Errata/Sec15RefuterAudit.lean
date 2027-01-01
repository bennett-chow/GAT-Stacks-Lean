module

public import Mathlib
public import GenericTypeI.Defs.Marking

@[expose] public section

noncomputable section

namespace GenericTypeI.Errata.Sec15RefuterAudit

/-! # Refuter audit for Sections 13 and 15

This file records Lean checks used by the report.  It contains:

* the scalar trace-block eigenvalue checks for the manuscript's operator
  on `g_S`, `x g_S`, `(x^2 - 2) g_S`;  this is **not** a model of the full
  Lichnerowicz operator on symmetric 2-tensors;
* the absence of a linear (Jordan) kernel direction on the scalar trace
  quadratics only;
* a refutation of the single global horizon exponent `D` displayed in
  Section 15, together with a two-exponent repair;
* sign and Jacobian checks for the chart velocity equation of
  `lem:signed-long-harmonic`;
* the determinant check for the scalar-test matrix of `prop:test`.

All proofs use only the three standard principles of Lean's logic.
-/

/-! ## 1. The scalar model operator on the cylinder -/

/-- The scalar part of the model operator
`L = Δ_f + 2 Rm` on trace tensors `u(x) g_S`, with `f = x^2/4`.
On functions of the axial coordinate this is
`u'' - (x/2) u' + u`.  Manuscript lines 13383--13396. -/
def scalarModel (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv u) x - (x / 2) * deriv u x + u x

/-- The scalar coefficient operator `Δ_f` acting on the axial coefficient
`u(x)` of a diagonal perturbation `u(x) dx^2`.  This is a scalar model only;
it is **not** a model of the full Lichnerowicz operator on symmetric
2-tensors. -/
def axialScalarModel (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv u) x - (x / 2) * deriv u x

/-- The derivative of a quadratic polynomial. -/
theorem hasDerivAt_quadratic (a b c x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y ^ 2 + b * y + c) (2 * a * x + b) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun y : ℝ => a * y ^ 2) (a * (2 * x)) x :=
    h1.const_mul a
  have h3 : HasDerivAt (fun y : ℝ => b * y) b x := by
    simpa using (hasDerivAt_id (x := x)).const_mul b
  have h4 : HasDerivAt (fun y : ℝ => a * y ^ 2 + b * y) (a * (2 * x) + b) x :=
    h2.add h3
  have h5 : HasDerivAt (fun y : ℝ => a * y ^ 2 + b * y + c) (a * (2 * x) + b) x :=
    h4.add_const c
  convert h5 using 1
  ring

/-- The derivative of a quadratic polynomial, as a function identity. -/
theorem deriv_quadratic (a b c : ℝ) :
    deriv (fun y : ℝ => a * y ^ 2 + b * y + c) = fun y => 2 * a * y + b := by
  funext x
  exact (hasDerivAt_quadratic a b c x).deriv

/-- The derivative of a linear polynomial. -/
theorem hasDerivAt_linear (a b x : ℝ) :
    HasDerivAt (fun y : ℝ => (2 * a) * y + b) (2 * a) x := by
  have h : HasDerivAt (fun y : ℝ => (2 * a) * y) (2 * a) x := by
    simpa using (hasDerivAt_id (x := x)).const_mul (2 * a)
  simpa using h.add_const b

/-- The derivative of a linear polynomial, as a function identity. -/
theorem deriv_linear (a b : ℝ) :
    deriv (fun y : ℝ => (2 * a) * y + b) = fun _ => 2 * a := by
  funext x
  exact (hasDerivAt_linear a b x).deriv

/-- On quadratic functions,
`L (a x^2 + b x + c) = 2a + (b/2) x + c`. -/
theorem scalarModel_quadratic (a b c x : ℝ) :
    scalarModel (fun y => a * y ^ 2 + b * y + c) x =
      2 * a + (b / 2) * x + c := by
  simp only [scalarModel, deriv_quadratic, deriv_linear]
  ring

/-- On quadratic axial coefficients,
`axialScalarModel (a x^2 + b x + c) = 2a - (b/2)x - a x^2`. -/
theorem axialScalarModel_quadratic (a b c x : ℝ) :
    axialScalarModel (fun y => a * y ^ 2 + b * y + c) x =
      2 * a - (b / 2) * x - a * x ^ 2 := by
  simp only [axialScalarModel, deriv_quadratic, deriv_linear]
  ring

/-- Constant scalar trace coefficients are annihilated up to the
normalization term: `L(c) = c`. -/
@[simp] theorem scalarModel_const (c x : ℝ) : scalarModel (fun _ => c) x = c := by
  simp [scalarModel]

/-- `e_0 = g_S` has model eigenvalue `1`. -/
@[simp] theorem scalarModel_e0 (x : ℝ) : scalarModel (fun _ => (1 : ℝ)) x = 1 := by
  rw [show (fun _ : ℝ => (1 : ℝ)) =
      (fun y => (0 : ℝ) * y ^ 2 + 0 * y + 1) by
    funext y
    ring]
  rw [scalarModel_quadratic]
  norm_num

/-- `e_1 = x g_S` has model eigenvalue `1/2`. -/
@[simp] theorem scalarModel_e1 (x : ℝ) : scalarModel (fun y => y) x = x / 2 := by
  have h := scalarModel_quadratic 0 1 0 x
  simpa [div_eq_mul_inv, mul_comm] using h

/-- `e_2 = (x^2 - 2) g_S` is in the kernel. -/
@[simp] theorem scalarModel_e2 (x : ℝ) : scalarModel (fun y => y ^ 2 - 2) x = 0 := by
  have h := scalarModel_quadratic 1 0 (-2) x
  simpa [sub_eq_add_neg] using h

/-- The displayed eigenvalue formula of the spherical-trace block on
`H_j(x) Y_l(ω) g_S`, manuscript line 13383:
`1 - j/2 - l(l+1)/2`.  `traceEigen_table` below is only a numerical
evaluation at selected modes; it does not prove the full spectral
theorem. -/
def traceEigen (j l : ℕ) : ℝ := 1 - (j : ℝ) / 2 - (l : ℝ) * (l + 1) / 2

/-- The values of the trace-block eigenvalue used in the text:
`e_0` has `1`, `e_1` has `1/2`, `e_2` has `0`, the spherical
`l=1, j=0` mode has `0`, and the trace-free `l=2` mode has `-2`. -/
theorem traceEigen_table :
    traceEigen 0 0 = 1 ∧ traceEigen 1 0 = 1 / 2 ∧
    traceEigen 2 0 = 0 ∧ traceEigen 0 1 = 0 ∧
    traceEigen 0 2 = -2 ∧ traceEigen 1 1 = -1 / 2 := by
  norm_num [traceEigen]

/-- The extra signed-axis zero mode `j=0, l=1` is strictly below the
top eigenvalue `1/2` on `e_0^⊥`, so it does not change the top
eigenspace `R e_1`. -/
theorem signed_zero_mode_below_top : traceEigen 0 1 < traceEigen 1 0 := by
  norm_num [traceEigen]

/-- Constant scalar axial coefficients are annihilated by the scalar
operator `axialScalarModel`.  This does **not** assert that the tensor `dx^2` lies
in the kernel of the full Lichnerowicz operator; that tensor statement is not
formalized here. -/
@[simp] theorem axialScalarModel_const (c x : ℝ) : axialScalarModel (fun _ => c) x = 0 := by
  simp [axialScalarModel]

/-! ### A diagonal symmetric 2-tensor model

The full Lichnerowicz operator on `Sym^2 T^*Z` is not formalized.  The
following is an explicit **diagonal** tensor model: a symmetric 2-tensor
of the form `a(x) g_S + b(x) dx^2` in the product frame of
`S^2_{√2} × ℝ`.  This is the invariant subspace containing the two
suspected zero modes `(x^2 - 2) g_S` and `dx^2`; the off-diagonal,
trace-free spherical and mixed blocks are not modeled.
-/

/-- A diagonal symmetric 2-tensor `a(x) g_S + b(x) dx^2` on the model
cylinder.  `trace` is the coefficient of `g_S`; `axial` is the coefficient
of `dx^2`. -/
structure DiagTensor where
  trace : ℝ → ℝ
  axial : ℝ → ℝ

@[ext] theorem DiagTensor.ext {T U : DiagTensor}
    (ht : ∀ x, T.trace x = U.trace x) (ha : ∀ x, T.axial x = U.axial x) : T = U := by
  cases T
  cases U
  simp only at ht ha
  congr
  · funext x
    exact ht x
  · funext x
    exact ha x

namespace DiagTensor

/-- The model metric `g_S` (trace coefficient `1`, axial `0`). -/
def gS : DiagTensor := ⟨fun _ => 1, fun _ => 0⟩

/-- The mode `x g_S`. -/
def xgS : DiagTensor := ⟨fun x => x, fun _ => 0⟩

/-- The mode `(x^2 - 2) g_S`. -/
def e2 : DiagTensor := ⟨fun x => x ^ 2 - 2, fun _ => 0⟩

/-- The axial tensor `dx^2`. -/
def dx2 : DiagTensor := ⟨fun _ => 0, fun _ => 1⟩

/-- Scalar multiplication of diagonal tensors. -/
def smul (c : ℝ) (T : DiagTensor) : DiagTensor :=
  ⟨fun x => c * T.trace x, fun x => c * T.axial x⟩

/-- The zero diagonal tensor. -/
def zero : DiagTensor := ⟨fun _ => 0, fun _ => 0⟩

/-- The block operator of the manuscript on the diagonal trace/axial
subspace: `u'' - (x/2)u' + u` on the trace coefficient and
`v'' - (x/2)v'` on the axial coefficient. -/
def L (T : DiagTensor) : DiagTensor :=
  ⟨scalarModel T.trace, axialScalarModel T.axial⟩

@[simp] theorem L_gS : L gS = gS := by
  ext x
  · simp only [L, gS]
    exact scalarModel_e0 x
  · simp only [L, gS]
    exact axialScalarModel_const 0 x

@[simp] theorem L_xgS : L xgS = smul (1 / 2) xgS := by
  ext x
  · simp only [L, xgS, smul]
    rw [scalarModel_e1]
    ring
  · simp only [L, xgS, smul]
    rw [axialScalarModel_const]
    ring

@[simp] theorem L_e2 : L e2 = zero := by
  ext x
  · simp only [L, e2, zero]
    exact scalarModel_e2 x
  · simp only [L, e2, zero]
    exact axialScalarModel_const 0 x

@[simp] theorem L_dx2 : L dx2 = zero := by
  ext x
  · simp only [L, dx2, zero]
    exact scalarModel_const 0 x
  · simp only [L, dx2, zero]
    exact axialScalarModel_const 1 x

end DiagTensor

/-- A quadratic diagonal tensor, written in the monomial basis
`(a x^2 + b x + c) g_S + (A x^2 + B x + C) dx^2`. -/
structure QuadDiag where
  ta : ℝ
  tb : ℝ
  tc : ℝ
  aa : ℝ
  ab : ℝ
  ac : ℝ

@[ext] theorem QuadDiag.ext {Q R : QuadDiag}
    (h1 : Q.ta = R.ta) (h2 : Q.tb = R.tb) (h3 : Q.tc = R.tc)
    (h4 : Q.aa = R.aa) (h5 : Q.ab = R.ab) (h6 : Q.ac = R.ac) : Q = R := by
  cases Q
  cases R
  simp_all

namespace QuadDiag

/-- The diagonal tensor represented by a `QuadDiag`. -/
def toDiag (Q : QuadDiag) : DiagTensor :=
  ⟨fun x => Q.ta * x ^ 2 + Q.tb * x + Q.tc,
   fun x => Q.aa * x ^ 2 + Q.ab * x + Q.ac⟩

/-- The block operator on quadratic diagonal tensors. -/
def L (Q : QuadDiag) : QuadDiag :=
  ⟨0, Q.tb / 2, 2 * Q.ta + Q.tc, -Q.aa, -Q.ab / 2, 2 * Q.aa⟩

/-- The zero quadratic tensor. -/
def zero : QuadDiag := ⟨0, 0, 0, 0, 0, 0⟩

instance : Zero QuadDiag := ⟨zero⟩

/-- The trace top mode `e_0 = 1 · g_S`. -/
def e0 : QuadDiag := ⟨0, 0, 1, 0, 0, 0⟩

/-- The trace mode `e_1 = x g_S`. -/
def e1 : QuadDiag := ⟨0, 1, 0, 0, 0, 0⟩

/-- The trace zero mode `e_2 = (x^2 - 2) g_S`. -/
def e2 : QuadDiag := ⟨1, 0, -2, 0, 0, 0⟩

/-- The axial kernel mode `dx^2`. -/
def dx2 : QuadDiag := ⟨0, 0, 0, 0, 0, 1⟩

/-- The axial mode `x dx^2`. -/
def axX : QuadDiag := ⟨0, 0, 0, 0, 1, 0⟩

/-- The axial mode `(x^2 - 2) dx^2`. -/
def axE2 : QuadDiag := ⟨0, 0, 0, 1, 0, -2⟩

/-- `L` on the quadratic model is the block operator of the manuscript. -/
theorem toDiag_L (Q : QuadDiag) : (L Q).toDiag = DiagTensor.L Q.toDiag := by
  ext x
  · simp [L, toDiag, DiagTensor.L, scalarModel_quadratic]
    ring
  · simp [L, toDiag, DiagTensor.L, axialScalarModel_quadratic]
    ring

@[simp] theorem L_e0 : L e0 = e0 := by
  ext <;> simp [L, e0]

@[simp] theorem L_e1 :
    L e1 = { ta := 0, tb := 1 / 2, tc := 0, aa := 0, ab := 0, ac := 0 } := by
  ext <;> simp [L, e1]

@[simp] theorem L_e2 :
    L e2 = { ta := 0, tb := 0, tc := 0, aa := 0, ab := 0, ac := 0 } := by
  ext <;> simp [L, e2]

@[simp] theorem L_dx2 :
    L dx2 = { ta := 0, tb := 0, tc := 0, aa := 0, ab := 0, ac := 0 } := by
  ext <;> simp [L, dx2]

@[simp] theorem L_axX :
    L axX = { ta := 0, tb := 0, tc := 0, aa := 0, ab := -1 / 2, ac := 0 } := by
  ext <;> simp [L, axX]

@[simp] theorem L_axE2 :
    L axE2 = { ta := 0, tb := 0, tc := 0, aa := -1, ab := 0, ac := 2 } := by
  ext <;> simp [L, axE2]

/-- The componentwise linear combination
`a e2 + b e1 + c e0 + A axE2 + B axX + C dx2`. -/
def linComb (a b c A B C : ℝ) : QuadDiag :=
  ⟨a, b, c - 2 * a, A, B, C - 2 * A⟩

/-- The six eigenvectors are linearly independent: the componentwise
linear combination vanishes only with all coefficients zero.  Together
with `quad_decomposition` this gives an eigenbasis of the quadratic
diagonal model. -/
theorem linComb_eq_zero {a b c A B C : ℝ}
    (h : linComb a b c A B C =
      { ta := 0, tb := 0, tc := 0, aa := 0, ab := 0, ac := 0 }) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ A = 0 ∧ B = 0 ∧ C = 0 := by
  have h1 : a = 0 := by simpa [linComb] using congrArg QuadDiag.ta h
  have h2 : b = 0 := by simpa [linComb] using congrArg QuadDiag.tb h
  have h3 : c - 2 * a = 0 := by simpa [linComb] using congrArg QuadDiag.tc h
  have h4 : A = 0 := by simpa [linComb] using congrArg QuadDiag.aa h
  have h5 : B = 0 := by simpa [linComb] using congrArg QuadDiag.ab h
  have h6 : C - 2 * A = 0 := by simpa [linComb] using congrArg QuadDiag.ac h
  constructor
  · exact h1
  constructor
  · exact h2
  constructor
  · linarith
  constructor
  · exact h4
  constructor
  · exact h5
  · linarith

/-- The six eigenvectors span the quadratic diagonal model, so the
restriction of `L` to this finite-dimensional space is diagonalizable;
there is no Jordan block on these modes.  The coefficients below are
exactly the coordinates in the eigenbasis. -/
theorem quad_decomposition (Q : QuadDiag) :
    Q = linComb Q.ta Q.tb (Q.tc + 2 * Q.ta)
      Q.aa Q.ab (Q.ac + 2 * Q.aa) := by
  ext <;> simp [linComb]

/-- On the reflected (even) quadratic subspace, every kernel vector is a
linear combination of `e_2` and `dx^2`; equivalently, the zero eigenspace
is `span{e_2, dx^2}`. -/
theorem reflected_quad_kernel {Q : QuadDiag} (hb : Q.tb = 0) (hab : Q.ab = 0)
    (hL : Q.L = 0) :
    Q = { ta := Q.ta, tb := 0, tc := -2 * Q.ta,
          aa := 0, ab := 0, ac := Q.ac } := by
  have hta : Q.L.ta = 0 := by rw [hL]; rfl
  have htb : Q.L.tb = 0 := by rw [hL]; rfl
  have htc : Q.L.tc = 0 := by rw [hL]; rfl
  have haa : Q.L.aa = 0 := by rw [hL]; rfl
  have hab' : Q.L.ab = 0 := by rw [hL]; rfl
  have hac : Q.L.ac = 0 := by rw [hL]; rfl
  simp [L] at htb htc haa hab' hac
  ext <;> simp <;> linarith

end QuadDiag

/-- The kernel of the **scalar trace-block** operator `L` on quadratics is
exactly `span {x^2 - 2}`: the coefficients satisfy `b = 0` and `c = -2a`.
The constant `1` is the top eigenvector (eigenvalue `1`), not a kernel vector.
This is only the scalar `u(x) g_S` trace block.  It does **not** model the
tensor `dx^2`, the `e_2` tensor block, Lie-derivative modes, or the full
Lichnerowicz operator, and it does not prove any Jordan-block statement. -/
theorem scalarModel_quadratic_eq_zero_iff (a b c : ℝ) :
    (∀ x : ℝ, scalarModel (fun y => a * y ^ 2 + b * y + c) x = 0) ↔
      b = 0 ∧ c = -2 * a := by
  constructor
  · intro h
    have h0 : 2 * a + c = 0 := by
      have := h 0
      rw [scalarModel_quadratic] at this
      simpa using this
    have h1 : 2 * a + (b / 2) + c = 0 := by
      have := h 1
      rw [scalarModel_quadratic] at this
      simpa using this
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩ x
    rw [scalarModel_quadratic]
    ring

/-! ## 2. The single horizon exponent `D` of Section 15 -/

/-- The signed-axis conditions displayed at manuscript lines
15605--15618: `1 < D`, `D < 2`, and `D (β + 1/2) > 1`. -/
def SignedHorizon (β D : ℝ) : Prop :=
  1 < D ∧ D < 2 ∧ 1 < D * (β + 1 / 2)

/-- The reflected-axis conditions displayed at manuscript lines
15606 and 15618: `D > max {1, 1/β}`, equivalently `1 < D`,
`1/β < D`, and `1 < D β` (for `β > 0`). -/
def ReflectedHorizon (β D : ℝ) : Prop :=
  1 < D ∧ 1 / β < D ∧ 1 < D * β

/-- A single exponent cannot satisfy the signed-axis bound `D < 2`
and the reflected-axis bound `D β > 1` when `0 < β < 1/2`.  This is
the arithmetic obstruction to the one global `D` fixed at
manuscript lines 15213--15240. -/
theorem no_single_horizon_exponent {β D : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (_hD1 : 1 < D) (hD2 : D < 2) : ¬ (1 < D * β) := by
  intro h
  have hDβ : D * β < 2 * β := by nlinarith
  have h2β : 2 * β < 1 := by nlinarith
  nlinarith

/-- No single `D` satisfies both the signed and reflected horizon
conditions when `0 < β < 1/2`.  This is the direct form of the
inconsistency between lines 15609 and 15611 of the manuscript. -/
theorem no_single_horizon_for_both {β D : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    ¬ (SignedHorizon β D ∧ ReflectedHorizon β D) := by
  rintro ⟨⟨hD1, hD2, _⟩, ⟨_, _, hDβ⟩⟩
  exact no_single_horizon_exponent hβ0 hβ hD1 hD2 hDβ

/-- With the signed `D`, the reflected final exponent
`D β - 1` is negative; the quotient in (eq:time-of-separation)
therefore blows up rather than tending to zero.  This is the exact
step that fails at manuscript line 17823 if the single `D` is used. -/
theorem reflected_final_exponent_negative {β D : ℝ} (hβ0 : 0 < β)
    (hβ : β < 1 / 2) (hD2 : D < 2) : D * β - 1 < 0 := by
  nlinarith

/-- The exact `D`-hypothesis conjunction of `paper:18024--18029` for
`prop:fixed-source-exclusion`: a single `D` with `D>1`, `D<2`,
`D(β+1/2)>1` and `Dβ>1` is impossible for `0<β<1/2`.  This is the
theorem-level connection between `no_single_horizon_for_both` and the
manuscript's fixed-source proposition. -/
theorem prop_fixed_source_D_hypotheses_false {β D : ℝ} (hβ0 : 0 < β)
    (hβ : β < 1 / 2) :
    ¬ (1 < D ∧ D < 2 ∧ 1 < D * (β + 1 / 2) ∧ 1 < D * β) := by
  rintro ⟨hD1, hD2, _hDsigned, hDβ⟩
  exact no_single_horizon_exponent hβ0 hβ hD1 hD2 hDβ

/-- The signed-axis interval is nonempty for every `0 < β < 1/2`. -/
theorem signed_horizon_nonempty {β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    ∃ D : ℝ, SignedHorizon β D := by
  refine ⟨2 - β / 4, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hfac : (2 - β / 4) * (β + 1 / 2) - 1 = β * (15 / 8 - β / 4) := by
      ring
    have hpos : 0 < β * (15 / 8 - β / 4) := by
      apply mul_pos hβ0
      nlinarith
    nlinarith

/-- The reflected-axis interval is nonempty for every `β > 0`. -/
theorem reflected_horizon_nonempty {β : ℝ} (hβ0 : 0 < β) :
    ∃ D : ℝ, ReflectedHorizon β D := by
  refine ⟨2 / β + 1, ?_, ?_, ?_⟩
  · have h : 0 < 2 / β := div_pos (by norm_num) hβ0
    linarith
  · have h : 1 / β < 2 / β := by
      rw [div_lt_div_iff_of_pos_right hβ0]
      norm_num
    linarith
  · field_simp [ne_of_gt hβ0]
    nlinarith

/-- With two separate exponents `D` (signed) and `D_ref` (reflected),
the displayed system is satisfiable for every `0 < β < 1/2`.
This is the minimal repair of the single-`D` notation. -/
theorem separate_horizon_exponents_work {β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    ∃ D Dref : ℝ, SignedHorizon β D ∧ ReflectedHorizon β Dref := by
  obtain ⟨D, hD⟩ := signed_horizon_nonempty hβ0 hβ
  obtain ⟨Dref, hDref⟩ := reflected_horizon_nonempty hβ0
  exact ⟨D, Dref, hD, hDref⟩

/-- With the two-exponent repair, both final exponents are positive. -/
theorem separate_final_exponents_positive {β D Dref : ℝ}
    (hD : SignedHorizon β D) (hDref : ReflectedHorizon β Dref) :
    0 < D * (β + 1 / 2) - 1 ∧ 0 < Dref * β - 1 := by
  rcases hD with ⟨_, _, hD⟩
  rcases hDref with ⟨_, _, hDref⟩
  constructor <;> linarith

/-- The signed value `D = 199995/100000` (the project's
`defaultExponents`) satisfies the signed constraints but not the
reflected constraint at `β = 1/18432`. -/
theorem numeric_signed_D_not_reflected :
    SignedHorizon (1 / 18432) (199995 / 100000) ∧
      ¬ ReflectedHorizon (1 / 18432) (199995 / 100000) := by
  constructor
  · norm_num [SignedHorizon]
  · norm_num [ReflectedHorizon]

/-- The reflected value `D_ref = 20000` satisfies the reflected
constraints but not the signed constraint `D < 2` at `β = 1/18432`. -/
theorem numeric_reflected_D_not_signed :
    ReflectedHorizon (1 / 18432) 20000 ∧
      ¬ SignedHorizon (1 / 18432) 20000 := by
  constructor <;> norm_num [SignedHorizon, ReflectedHorizon]

/-- The two numerical values together satisfy both cases, which is
the minimal repair. -/
theorem numeric_separate_horizons :
    SignedHorizon (1 / 18432) (199995 / 100000) ∧
      ReflectedHorizon (1 / 18432) 20000 := by
  constructor <;> norm_num [SignedHorizon, ReflectedHorizon]

/-- The algebra of `eq:proper-moving-direction` (`paper:15372--15375`):
with `b = g_a/T_a`, `b' = g_b/T_b`, `h = (b'-b)/γ` and
`ΔT = T_b - T_a`, one has `T_b γ h = g_b - g_a - ΔT b`.
This is the exact rescaling identity used in the category argument. -/
theorem proper_moving_direction {Ta Tb ga gb : ℝ} (hTa : Ta ≠ 0) (hTb : Tb ≠ 0) :
    Tb * (gb / Tb - ga / Ta) = gb - ga - (Tb - Ta) * (ga / Ta) := by
  field_simp [hTa, hTb]
  ring

/-! ## 2b. The full exponent system of paper:15605--15626 -/

/-- The exponent system displayed at `paper/generic-type-i.tex:15605--15626`,
with the single manuscript `D` split into `D` (signed) and `Dref`
(reflected).  The fields are the displayed inequalities; the derived
lemmas below are the inequalities actually invoked at
`paper:17299--17841` and `paper:18022--18119`. -/
structure CylinderExponentSystem where
  ECyl : ℝ
  EUnder : ℝ
  E : ℝ
  beta : ℝ
  betaCyl : ℝ
  D : ℝ
  Dref : ℝ
  alpha : ℝ
  a0 : ℝ
  ell : ℝ
  P : ℝ
  m : ℕ
  hECyl : ECyl ≤ E
  hEUnder : EUnder ≤ E
  hE : 1 < E
  hbeta0 : 0 < beta
  hbeta : beta < 1 / 9216
  hbetaCyl : beta < betaCyl
  hm : 2 ≤ m
  hD1 : 1 < D
  hD2 : D < 2
  hDsigned : 1 < D * (beta + 1 / 2)
  hDref1 : 1 < Dref
  hDrefBeta : 1 / beta < Dref
  hDrefProd : 1 < Dref * beta
  halpha1 : D / 2 < alpha
  halpha2 : alpha < 1
  ha00 : 0 < a0
  ha0D : a0 < D
  ha0inv : a0 < (2 * E + 2)⁻¹
  ha0signed : a0 * (E - 1 / 2) < 1 - D / 2
  hell1 : 1 / 2 < ell
  hellm : ell < (m : ℝ)
  hP : (m : ℝ) + 3 < P

def defaultSystem : CylinderExponentSystem where
  ECyl := 2
  EUnder := 2
  E := 2
  beta := 1 / 18432
  betaCyl := 1 / 10000
  D := 199995 / 100000
  Dref := 20000
  alpha := 99999 / 100000
  a0 := 1 / 200000
  ell := 1
  P := 6
  m := 2
  hECyl := by norm_num
  hEUnder := by norm_num
  hE := by norm_num
  hbeta0 := by norm_num
  hbeta := by norm_num
  hbetaCyl := by norm_num
  hm := by norm_num
  hD1 := by norm_num
  hD2 := by norm_num
  hDsigned := by norm_num
  hDref1 := by norm_num
  hDrefBeta := by norm_num
  hDrefProd := by norm_num
  halpha1 := by norm_num
  halpha2 := by norm_num
  ha00 := by norm_num
  ha0D := by norm_num
  ha0inv := by norm_num
  ha0signed := by norm_num
  hell1 := by norm_num
  hellm := by norm_num
  hP := by norm_num

/-- Bridge from the local full system to the project's `CylinderExponents`
API (`GenericTypeI/Defs/Marking.lean:370--419`). -/
def CylinderExponentSystem.toProject (X : CylinderExponentSystem) :
    GenericTypeI.CylinderExponents where
  ECyl := X.ECyl
  betaCyl := X.betaCyl
  EUnder := X.EUnder
  Eexp := X.E
  beta := X.beta
  D := X.D
  Dref := X.Dref
  alpha := X.alpha
  a0 := X.a0
  ell := X.ell
  m := X.m
  kHarmonic := 4
  k := 8
  P := X.P
  E_gt_one := X.hE
  E_ge_cyl := X.hECyl
  E_ge_under := X.hEUnder
  beta_pos := X.hbeta0
  beta_lt := X.hbeta
  beta_lt_cyl := X.hbetaCyl
  D_gt_one := X.hD1
  D_lt_two := X.hD2
  D_beta_signed := X.hDsigned
  Dref_gt_inv_beta := X.hDrefBeta
  Dref_beta_reflected := by simpa using X.hDrefProd
  alpha_gt := X.halpha1
  alpha_lt_one := X.halpha2
  a0_pos := X.ha00
  a0_lt_D := X.ha0D
  a0_lt_inv := X.ha0inv
  a0_signed := X.ha0signed
  two_a0 := by
    have hE2 : 4 < 2 * X.E + 2 := by nlinarith [X.hE]
    have hpos : 0 < 2 * X.E + 2 := by nlinarith [X.hE]
    have hinv : (2 * X.E + 2)⁻¹ < (4 : ℝ)⁻¹ := by
      rw [inv_lt_inv₀ hpos (by norm_num)]
      exact hE2
    have ha0 : X.a0 < 1 / 4 := by
      have := lt_trans X.ha0inv hinv
      simpa using this
    nlinarith [X.hD1]
  m_ge_two := X.hm
  kHarmonic_ge_four := by norm_num
  k_ge_harmonic := by norm_num
  k_ge_five := by norm_num
  P_gt := X.hP
  ell_gt_half := X.hell1
  ell_lt_m := X.hellm

/-- The project `CylinderExponents` obtained from the default system has the
expected `D` and `Dref` values. -/
theorem defaultSystem_toProject_D :
    defaultSystem.toProject.D = 199995 / 100000 ∧
      defaultSystem.toProject.Dref = 20000 := by
  constructor <;> rfl

namespace CylinderExponentSystem

variable (X : CylinderExponentSystem)

theorem beta_lt_half : X.beta < 1 / 2 := by nlinarith [X.hbeta]

theorem a0_signed_E_plus_half_lt_one : X.a0 * (X.E + 1 / 2) < 1 := by
  have hpos : 0 < 2 * X.E + 2 := by nlinarith [X.hE]
  have hlt : X.E + 1 / 2 < 2 * X.E + 2 := by nlinarith [X.hE]
  have h4 : (2 * X.E + 2)⁻¹ * (X.E + 1 / 2) < 1 := by
    rw [inv_mul_lt_one₀ hpos]
    nlinarith
  have h3 : X.a0 * (X.E + 1 / 2) < (2 * X.E + 2)⁻¹ * (X.E + 1 / 2) := by
    exact mul_lt_mul_of_pos_right X.ha0inv (by nlinarith [X.hE])
  linarith

theorem a0_reflected_E_plus_one_lt_one : X.a0 * (X.E + 1) < 1 := by
  have hpos : 0 < 2 * X.E + 2 := by nlinarith [X.hE]
  have hlt : X.E + 1 < 2 * X.E + 2 := by nlinarith [X.hE]
  have h4 : (2 * X.E + 2)⁻¹ * (X.E + 1) < 1 := by
    rw [inv_mul_lt_one₀ hpos]
    nlinarith
  have h3 : X.a0 * (X.E + 1) < (2 * X.E + 2)⁻¹ * (X.E + 1) := by
    exact mul_lt_mul_of_pos_right X.ha0inv (by nlinarith [X.hE])
  linarith

theorem a0_signed_two_E_sub_half_lt_one : X.a0 * (2 * X.E - 1 / 2) < 1 := by
  have hpos : 0 < 2 * X.E + 2 := by nlinarith [X.hE]
  have hlt : 2 * X.E - 1 / 2 < 2 * X.E + 2 := by nlinarith
  have h4 : (2 * X.E + 2)⁻¹ * (2 * X.E - 1 / 2) < 1 := by
    rw [inv_mul_lt_one₀ hpos]
    nlinarith
  have h3 : X.a0 * (2 * X.E - 1 / 2) < (2 * X.E + 2)⁻¹ * (2 * X.E - 1 / 2) := by
    exact mul_lt_mul_of_pos_right X.ha0inv (by nlinarith [X.hE])
  linarith

theorem a0_reflected_two_E_lt_one : X.a0 * (2 * X.E) < 1 := by
  have hpos : 0 < 2 * X.E + 2 := by nlinarith [X.hE]
  have hlt : 2 * X.E < 2 * X.E + 2 := by nlinarith
  have h4 : (2 * X.E + 2)⁻¹ * (2 * X.E) < 1 := by
    rw [inv_mul_lt_one₀ hpos]
    nlinarith
  have h3 : X.a0 * (2 * X.E) < (2 * X.E + 2)⁻¹ * (2 * X.E) := by
    exact mul_lt_mul_of_pos_right X.ha0inv (by nlinarith [X.hE])
  linarith

theorem two_a0_lt_three_halves_D : 2 * X.a0 < (1 + 1 / 2) * X.D := by
  have hE2 : 4 < 2 * X.E + 2 := by nlinarith [X.hE]
  have hpos : 0 < 2 * X.E + 2 := by nlinarith [X.hE]
  have hinv : (2 * X.E + 2)⁻¹ < (4 : ℝ)⁻¹ := by
    rw [inv_lt_inv₀ hpos (by norm_num)]
    exact hE2
  have ha0 : X.a0 < (4 : ℝ)⁻¹ := lt_trans X.ha0inv hinv
  have ha0' : X.a0 < 1 / 4 := by simpa using ha0
  nlinarith [X.hD1]

theorem two_a0_lt_D : 2 * X.a0 < X.D := by
  have hE2 : 4 < 2 * X.E + 2 := by nlinarith [X.hE]
  have hpos : 0 < 2 * X.E + 2 := by nlinarith [X.hE]
  have hinv : (2 * X.E + 2)⁻¹ < (4 : ℝ)⁻¹ := by
    rw [inv_lt_inv₀ hpos (by norm_num)]
    exact hE2
  have ha0 : X.a0 < (4 : ℝ)⁻¹ := lt_trans X.ha0inv hinv
  have ha0' : X.a0 < 1 / 4 := by simpa using ha0
  nlinarith [X.hD1]

theorem a0_lt_Dref : X.a0 < X.Dref := by
  have hbeta : X.beta < 1 / 2 := X.beta_lt_half
  have h2 : (2 : ℝ) < 1 / X.beta := by
    rw [lt_div_iff₀ X.hbeta0]
    nlinarith
  have h3 : (2 : ℝ) < X.Dref := lt_trans h2 X.hDrefBeta
  nlinarith [X.ha0D, X.hD2]

theorem signed_final_exponent_pos : 0 < X.D * (X.beta + 1 / 2) - 1 := by
  linarith [X.hDsigned]

theorem reflected_final_exponent_pos : 0 < X.Dref * X.beta - 1 := by
  linarith [X.hDrefProd]

theorem signed_displacement_decay : 0 < 1 - X.D / 2 - X.a0 * (X.E - 1 / 2) := by
  linarith [X.ha0signed]

theorem a0_one_plus_beta_lt_one : X.a0 * (1 + X.beta) < 1 := by
  have hE2 : 4 < 2 * X.E + 2 := by nlinarith [X.hE]
  have hpos : 0 < 2 * X.E + 2 := by nlinarith [X.hE]
  have hinv : (2 * X.E + 2)⁻¹ < (4 : ℝ)⁻¹ := by
    rw [inv_lt_inv₀ hpos (by norm_num)]
    exact hE2
  have ha0 : X.a0 < (4 : ℝ)⁻¹ := lt_trans X.ha0inv hinv
  have ha0' : X.a0 < 1 / 4 := by simpa using ha0
  have hb : 1 + X.beta < 3 / 2 := by linarith [X.beta_lt_half]
  have hprod1 : X.a0 * (1 + X.beta) < (1 / 4) * (1 + X.beta) := by
    exact mul_lt_mul_of_pos_right ha0' (by linarith [X.hbeta0])
  have hprod2 : (1 / 4) * (1 + X.beta) < (1 / 4) * (3 / 2) := by
    exact mul_lt_mul_of_pos_left hb (by norm_num)
  norm_num at hprod2
  linarith

theorem signed_K_gt_one : 1 < X.D / X.a0 := by
  exact (one_lt_div X.ha00).mpr X.ha0D

theorem reflected_K_gt_one : 1 < X.Dref / X.a0 := by
  exact (one_lt_div X.ha00).mpr X.a0_lt_Dref

theorem F_range {S F H : ℝ} (h1 : S + 4 ≤ F) (h2 : F ≤ H) :
    4 ≤ F - S ∧ F - S ≤ H - S := by
  constructor <;> linarith

end CylinderExponentSystem

namespace CylinderExponentSystem

variable (X : CylinderExponentSystem)

theorem log_inv_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < Real.log (1 / γ) := by
  have h : 1 < 1 / γ := by
    rw [lt_div_iff₀ hγ0]
    linarith
  exact Real.log_pos h

theorem S_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < X.a0 * Real.log (1 / γ) := by
  exact mul_pos X.ha00 (log_inv_pos hγ0 hγ1)

theorem H_signed_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < X.D * Real.log (1 / γ) := by
  exact mul_pos (by linarith [X.hD1]) (log_inv_pos hγ0 hγ1)

theorem H_reflected_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < X.Dref * Real.log (1 / γ) := by
  exact mul_pos (by linarith [X.hDref1]) (log_inv_pos hγ0 hγ1)

theorem H_minus_S_signed_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < X.D * Real.log (1 / γ) - X.a0 * Real.log (1 / γ) := by
  have hlog : 0 < Real.log (1 / γ) := log_inv_pos hγ0 hγ1
  have h : 0 < X.D - X.a0 := by linarith [X.ha0D]
  nlinarith

theorem H_minus_S_reflected_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < X.Dref * Real.log (1 / γ) - X.a0 * Real.log (1 / γ) := by
  have hlog : 0 < Real.log (1 / γ) := log_inv_pos hγ0 hγ1
  have h : 0 < X.Dref - X.a0 := by linarith [X.a0_lt_Dref]
  nlinarith

theorem one_sub_D_half_pos : 0 < 1 - X.D / 2 := by linarith [X.hD2]

theorem alpha_pos : 0 < X.alpha := by linarith [X.hD1, X.halpha1]

theorem Dref_gt_two : 2 < X.Dref := by
  have hbeta : X.beta < 1 / 2 := X.beta_lt_half
  have h2 : (2 : ℝ) < 1 / X.beta := by
    rw [lt_div_iff₀ X.hbeta0]
    nlinarith
  exact lt_trans h2 X.hDrefBeta

theorem a0_lt_two : X.a0 < 2 := by linarith [X.ha0D, X.hD2]

/-- The inequalities invoked in the signed case:
`1 - D/2 > 0` (the `e^{H/2}γ` term),
`D(β+1/2)-1 > 0` (the final exponent),
`1 - D/2 - a₀(E-1/2) > 0` (the first-exit displacement),
`a₀(E+1/2) < 1`, `a₀(2E-1/2) < 1`, `2a₀ < 3D/2`, and `D/a₀ > 1`.
The corresponding manuscript lines are 15609, 15613, 15623--15624,
15705, 17820 and 18029. -/
theorem signed_invariants :
    0 < 1 - X.D / 2 ∧
    0 < X.D * (X.beta + 1 / 2) - 1 ∧
    0 < 1 - X.D / 2 - X.a0 * (X.E - 1 / 2) ∧
    X.a0 * (X.E + 1 / 2) < 1 ∧
    X.a0 * (2 * X.E - 1 / 2) < 1 ∧
    2 * X.a0 < (1 + 1 / 2) * X.D ∧
    1 < X.D / X.a0 := by
  refine ⟨X.one_sub_D_half_pos, X.signed_final_exponent_pos,
    X.signed_displacement_decay, X.a0_signed_E_plus_half_lt_one,
    X.a0_signed_two_E_sub_half_lt_one, X.two_a0_lt_three_halves_D,
    X.signed_K_gt_one⟩

/-- The inequalities invoked in the reflected case:
`D_ref β - 1 > 0`, `a₀(E+1) < 1`, `a₀(2E) < 1`,
`2a₀ < D`, and `D_ref/a₀ > 1`.
The corresponding manuscript lines are 15611, 15623--15624,
15706, 17823 and 18029. -/
theorem reflected_invariants :
    0 < X.Dref * X.beta - 1 ∧
    X.a0 * (X.E + 1) < 1 ∧
    X.a0 * (2 * X.E) < 1 ∧
    2 * X.a0 < X.D ∧
    1 < X.Dref / X.a0 := by
  refine ⟨X.reflected_final_exponent_pos, X.a0_reflected_E_plus_one_lt_one,
    X.a0_reflected_two_E_lt_one, X.two_a0_lt_D,
    X.reflected_K_gt_one⟩

end CylinderExponentSystem


/-- The default exponent system, used as an explicit satisfiability witness. -/
theorem defaultSystem_signed_final :
    0 < defaultSystem.D * (defaultSystem.beta + 1 / 2) - 1 :=
  defaultSystem.signed_final_exponent_pos

/-- The default exponent system, used as an explicit satisfiability witness. -/
theorem defaultSystem_reflected_final :
    0 < defaultSystem.Dref * defaultSystem.beta - 1 :=
  defaultSystem.reflected_final_exponent_pos

/-- The signed case is satisfiable. -/
theorem signed_case_satisfiable :
    ∃ X : CylinderExponentSystem, 0 < X.D * (X.beta + 1 / 2) - 1 :=
  ⟨defaultSystem, defaultSystem_signed_final⟩

/-- The reflected case is satisfiable. -/
theorem reflected_case_satisfiable :
    ∃ X : CylinderExponentSystem, 0 < X.Dref * X.beta - 1 :=
  ⟨defaultSystem, defaultSystem_reflected_final⟩

/-! ## 3. Chart velocity, translation, and the Jacobian factor -/

/-- A normalized chart with scale `exp (-s/2)` and physical offset `c`:
`F_s(x) = exp (-s/2) x + c`.  This is the scaling used in
`Q_s = e^s F_s^* g(T - e^{-s})` (manuscript line 13181). -/
def chart (s c x : ℝ) : ℝ := Real.exp (-s / 2) * x + c

/-- The inverse chart `F_s^{-1}(y) = exp (s/2) (y - c)`. -/
def chartInv (s c y : ℝ) : ℝ := Real.exp (s / 2) * (y - c)

/-- The chart velocity `V_s = (dF_s)^{-1} ∂_s F_s = -x/2 ∂_x`. -/
def chartVelocity (x : ℝ) : ℝ := -x / 2

/-- The right side of the axial chart equation for a constant
translation `u_s(x) = x + e^{s/2} b_0` is `(1/2) e^{s/2} b_0`. -/
theorem constant_translation_chart_rhs (s b0 x : ℝ) :
    chartVelocity x - chartVelocity (x + Real.exp (s / 2) * b0) =
      (1 / 2) * Real.exp (s / 2) * b0 := by
  simp [chartVelocity]
  ring

/-- The constant normalized translation `u_s(x) = x + e^{s/2} b_0`
has the derivative required by the axial chart equation
`∂_s u = du(V_1) - V_0 ∘ u`, with reaction `+1/2`. -/
theorem constant_translation_hasDerivAt (s b0 x : ℝ) :
    HasDerivAt (fun t : ℝ => x + Real.exp (t / 2) * b0)
      (chartVelocity x - chartVelocity (x + Real.exp (s / 2) * b0)) s := by
  rw [constant_translation_chart_rhs]
  have hlin : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) s := by
    simpa using (hasDerivAt_id (x := s)).div_const 2
  have hExp : HasDerivAt (fun t : ℝ => Real.exp (t / 2))
      (Real.exp (s / 2) * (1 / 2)) s := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (s / 2)).comp s hlin
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (t / 2) * b0)
      ((Real.exp (s / 2) * (1 / 2)) * b0) s := hExp.mul_const b0
  have h3 := h2.const_add x
  convert h3 using 1
  ring

/-- The physical displacement corresponding to a constant normalized
translation is constant: composing the two charts gives
`F_0(u_s(F_1^{-1}(y))) = y + c_0 - c_1 + b_0`, so the factor
`e^{-s/2}` in the pullback is exactly the inverse of the `e^{s/2}`
growth of the normalized translation. -/
theorem physical_displacement_constant (s c0 c1 b0 y : ℝ) :
    chart s c0 (chartInv s c1 y + Real.exp (s / 2) * b0) =
      y + c0 - c1 + b0 := by
  unfold chart chartInv
  have h : Real.exp (-s / 2) * Real.exp (s / 2) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  calc
    Real.exp (-s / 2) * (Real.exp (s / 2) * (y - c1) +
        Real.exp (s / 2) * b0) + c0
        = (Real.exp (-s / 2) * Real.exp (s / 2)) * (y - c1 + b0) + c0 := by
          ring
    _ = y - c1 + b0 + c0 := by rw [h]; ring
    _ = y + c0 - c1 + b0 := by ring

/-! ## 4. The scalar-test determinant and normalization -/

/-- The determinant formula of the limiting two-test matrix of
`prop:test` (manuscript lines 17030--17032):
`[[-1, -m - 2 P''], [0, -σ^2]]`.  This is the formula itself;
`scalarTestDet_eq` is definitional and does not prove the convergence
of the two columns or the Fischer--Marsden identity. -/
def scalarTestDet (m P2 σ2 : ℝ) : ℝ :=
  (-1 : ℝ) * (-σ2) - (-m - 2 * P2) * 0

/-- Its determinant is `σ^2 > 0`. -/
theorem scalarTestDet_eq (m P2 σ2 : ℝ) :
    scalarTestDet m P2 σ2 = σ2 := by
  simp [scalarTestDet]

/-- Numerical evaluations of the model scalar-curvature variations used
in `prop:test`: `DR(e_0) = -1`, `DR(e_1) = -x`,
`DR(e_2) = -(x^2 - 2) - 4`.  These three declarations are arithmetic
tautologies checking the displayed right-hand sides; they do not derive
`DR(u g_S) = -u - 2u''` (manuscript line 17030).  The derivation is the
paper-level Fischer--Marsden/warped-product computation. -/
theorem scalarVariation_e0 (_x : ℝ) :
    -(1 : ℝ) - 2 * (0 : ℝ) = -1 := by ring

theorem scalarVariation_e1 (x : ℝ) :
    -x - 2 * (0 : ℝ) = -x := by ring

theorem scalarVariation_e2 (x : ℝ) :
    -(x ^ 2 - 2) - 2 * (2 : ℝ) = -x ^ 2 - 2 := by ring

end GenericTypeI.Errata.Sec15RefuterAudit

end
