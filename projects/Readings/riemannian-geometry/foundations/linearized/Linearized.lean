import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linter.Lint

/-!
# Linearized isometric embeddings

All matrix entries are taken in an oriented orthonormal principal frame.
The last argument uses the integral identity from the written proof.
It does not formalize Fredholm theory or construct a solution of the PDE.
-/

noncomputable section
open MeasureTheory

namespace WeylLinear

/-- Entries 11, 12 and 22 of a symmetric bilinear form. -/
@[ext] structure Form where
  /-- First diagonal entry. -/
  a : ℝ
  /-- Common off-diagonal entry. -/
  b : ℝ
  /-- Second diagonal entry. -/
  c : ℝ

/-- The pairing of symmetric tensors in an orthonormal frame. -/
def pair (z w : Form) := z.a * w.a + 2 * z.b * w.b + z.c * w.c

/-- Diagonal second fundamental form with principal curvatures x and y. -/
def shape (x y : ℝ) : Form := ⟨x, 0, y⟩

/-- The metric variation from tangential strain t and normal speed f. -/
def strain (x y f : ℝ) (t : Form) : Form := ⟨t.a + 2*f*x, t.b, t.c + 2*f*y⟩

/-- Recover the normal speed by taking the trace. -/
def speed (x y : ℝ) (t z : Form) := (z.a + z.c - (t.a + t.c))/(2*(x+y))

/-- Two components which vanish on the normal direction. -/
def reduceForm (x y : ℝ) (z : Form) := (y*z.a - x*z.c, z.b)

variable {x y : ℝ}

theorem normal_removed (x y f : ℝ) (t : Form) :
    reduceForm x y (strain x y f t) = reduceForm x y t := by
  ext <;> simp [strain, reduceForm]
  ring

theorem trace_recovers (hx : 0 < x) (hy : 0 < y) (f : ℝ) (t : Form) :
    speed x y t (strain x y f t) = f := by
  simp only [strain, speed]
  field_simp
  ring

theorem lift_solution (hx : 0 < x) (hy : 0 < y) (t z : Form)
    (h : reduceForm x y t = reduceForm x y z) :
    strain x y (speed x y t z) t = z := by
  simp only [reduceForm, Prod.mk.injEq] at h
  ext <;> simp only [speed, strain]
  · field_simp
    linear_combination h.1
  · exact h.2
  · field_simp
    linear_combination -h.1

/-- The symbol of the Lie derivative applied to components u and v. -/
def symbol (r s u v : ℝ) : Form := ⟨2*r*u, r*v+s*u, 2*s*v⟩

/-- Determinant of the reduced two by two system. -/
def disc (x y r s : ℝ) := 2 * (y*r^2 + x*s^2)

theorem symbol_adjugate (x y r s u v : ℝ) :
    let b := reduceForm x y (symbol r s u v)
    r*b.1 + 2*x*s*b.2 = disc x y r s * u ∧
      -s*b.1 + 2*y*r*b.2 = disc x y r s * v := by
  dsimp [reduceForm, symbol, disc]
  constructor <;> ring

theorem symbol_bound {m r s : ℝ} (hx : m ≤ x) (hy : m ≤ y) :
    2*m*(r^2+s^2) ≤ disc x y r s := by
  unfold disc
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg s),
    mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg r)]

theorem elliptic (hx : 0 < x) (hy : 0 < y) {r s u v : ℝ}
    (h : 0 < r^2+s^2) (zero : reduceForm x y (symbol r s u v) = (0,0)) :
    u = 0 ∧ v = 0 := by
  have pos : 0 < disc x y r s :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (lt_min hx hy)) h)
      (symbol_bound (min_le_left _ _) (min_le_right _ _))
  have e := symbol_adjugate x y r s u v
  simp only [zero, mul_zero, add_zero, zero_eq_mul, pos.ne', false_or] at e
  exact e

theorem flat_failure :
    reduceForm 1 0 (symbol 1 0 1 0) = (0,0) := by
  norm_num [reduceForm, symbol]

theorem pairing (r s u v : ℝ) (z : Form) :
    pair z (symbol r s u v) = 2*((r*z.a + s*z.b)*u + (r*z.b + s*z.c)*v) := by
  unfold pair symbol
  ring

/-- Trace and determinant of the product of z with the positive quarter-turn. -/
theorem quarter_turn (z : Form) :
    z.b + -z.b = 0 ∧ z.b * (-z.b) - (-z.a)*z.c = z.a*z.c-z.b^2 := by
  constructor <;> ring

/-- Signed area of the two columns of the symmetric form. -/
def area (z : Form) : ℝ := z.a*z.c-z.b^2

theorem weighted_squares (x y : ℝ) (z : Form) (h : pair z (shape x y) = 0) :
    y * area z = -x*z.a^2-y*z.b^2 := by
  simp only [pair, shape, mul_zero, add_zero] at h
  unfold area
  linear_combination z.a * h

theorem sign (hx : 0 < x) (hy : 0 < y) (z : Form) (h : pair z (shape x y) = 0) :
    area z ≤ 0 := by
  have e := weighted_squares x y z h
  apply le_of_mul_le_mul_left _ hy
  rw [mul_zero, e]
  nlinarith [mul_nonneg hx.le (sq_nonneg z.a), mul_nonneg hy.le (sq_nonneg z.b)]

theorem equality (hx : 0 < x) (hy : 0 < y) (z : Form)
    (h : pair z (shape x y) = 0) (hz : area z = 0) : z = ⟨0,0,0⟩ := by
  have e := weighted_squares x y z h
  rw [hz, mul_zero] at e
  have a : z.a = 0 := by
    by_contra hn
    nlinarith [mul_pos hx (sq_pos_of_ne_zero hn), mul_nonneg hy.le (sq_nonneg z.b)]
  have b : z.b = 0 := by
    by_contra hn
    nlinarith [mul_pos hy (sq_pos_of_ne_zero hn), mul_nonneg hx.le (sq_nonneg z.a)]
  simp [pair, shape, a, hy.ne'] at h
  exact Form.ext a b h

theorem vanishing {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (μ : Measure M) [Measure.IsOpenPosMeasure μ] (s k₁ k₂ : M → ℝ) (z : M → Form)
    (support : ∀ p, 0 < s p) (hx : ∀ p, 0 < k₁ p) (hy : ∀ p, 0 < k₂ p)
    (orthogonal : ∀ p, pair (z p) (shape (k₁ p) (k₂ p)) = 0)
    (cont : Continuous fun p => 2*s p*area (z p))
    (int : Integrable (fun p => 2*s p*area (z p)) μ)
    (stokes : ∫ p, 2*s p*area (z p) ∂μ = 0) (p : M) :
    z p = ⟨0,0,0⟩ := by
  apply equality (hx p) (hy p) _ (orthogonal p)
  by_contra h
  have nonneg : 0 ≤ fun q => -(2*s q*area (z q)) :=
    fun q => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (by norm_num) (support q)).le (sign (hx q) (hy q) _ (orthogonal q)))
  have ne : -(2*s p*area (z p)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_pos (by norm_num) (support p)).ne' h)
  have pos := integral_pos_of_integrable_nonneg_nonzero (x := p) cont.neg int.neg nonneg ne
  simp only [Pi.neg_apply, integral_neg, stokes, neg_zero, lt_self_iff_false] at pos

end WeylLinear
