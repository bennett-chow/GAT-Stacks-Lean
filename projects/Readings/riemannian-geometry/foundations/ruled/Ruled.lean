import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linter.Lint

/-!
# Curvature along a ruling

Work with a chosen smooth family of straight rulings and an orthogonal
unit-speed transversal. The variable s is signed distance along a ruling.
See Hicks, Notes on Differential Geometry, §2.5, example 6.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open Filter
open scoped Topology RealInnerProductSpace

namespace RuledSurface

section Normal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N : ℝ → V} {W : V} {s : ℝ}

theorem pair {A : ℝ → V} {D : V} (hn : HasDerivAt N W s) (ha : HasDerivAt A D s)
    (h : ∀ᶠ u in 𝓝 s, ⟪N u, A u⟫ = 0) : ⟪W, A s⟫ = -⟪N s, D⟫ := by
  have hz : HasDerivAt (fun u => ⟪N u, A u⟫) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h
  have e := (hn.inner ℝ ha).unique hz
  rw [add_comm] at e
  exact eq_neg_of_add_eq_zero_left e

theorem ruling (X : V) (hn : HasDerivAt N W s)
    (h : ∀ᶠ u in 𝓝 s, ⟪N u, X⟫ = 0) : ⟪W, X⟫ = 0 := by
  simpa using pair hn (hasDerivAt_const s X) h

theorem transverse (T D : V) (s : ℝ) :
    HasDerivAt (fun u : ℝ => T + u • D) D s := by
  refine (HasDerivAt.add (hasDerivAt_const s T) ((hasDerivAt_id' s).smul_const D)).congr_deriv ?_
  rw [zero_add, one_smul]

theorem mixed (T D : V) (hn : HasDerivAt N W s)
    (h : ∀ᶠ u in 𝓝 s, ⟪N u, T + u • D⟫ = 0) :
    ⟪W, T + s • D⟫ = -⟪N s, D⟫ :=
  pair hn (transverse T D s) h

theorem rotating_normal (T Z D : V) (a c s : ℝ)
    (ht : ⟪T, D⟫ = -a) (hz : ⟪Z, D⟫ = c) :
    ⟪(-(s*c)) • T + (1-a*s) • Z, D⟫ = c := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ht, hz]
  ring

end Normal

/-- Squared length of the transverse coordinate vector. -/
def G (a c s : ℝ) : ℝ := (1 - a*s)^2 + (c*s)^2

/-- Signed curvature computed on the regular locus. -/
def K (a c s : ℝ) : ℝ := -(c^2) / G a c s ^ 2

/-- Signed position of the closest approach to the neighboring ruling,
in the limiting calculation with nonconstant ruling direction. -/
def center (a c : ℝ) : ℝ := a / (a^2 + c^2)

/-- Signed distribution parameter in an oriented frame. -/
def pitch (a c : ℝ) : ℝ := c / (a^2 + c^2)

variable {a c s : ℝ}

theorem gauss (b : ℝ) (h : 0 < G a c s) :
    (0 * b - (-c / Real.sqrt (G a c s))^2) / G a c s = K a c s := by
  rw [zero_mul, zero_sub, div_pow, Real.sq_sqrt h.le, neg_sq]
  unfold K
  rw [← neg_div, div_div, pow_two (G a c s)]

theorem nonpositive (a c s : ℝ) : K a c s ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)

theorem flat (h : 0 < G a c s) : K a c s = 0 ↔ c = 0 := by
  unfold K
  simp [div_eq_zero_iff, h.ne']

theorem singular (a c s : ℝ) : G a c s = 0 ↔ c = 0 ∧ a*s = 1 := by
  constructor
  · intro h
    unfold G at h
    have ht : 1 - a*s = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c*s)])
    have hu : c*s = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (1-a*s)])
    have hs : s ≠ 0 := by
      intro e
      simp [e] at ht
    exact ⟨(mul_eq_zero.mp hu).resolve_right hs, (sub_eq_zero.mp ht).symm⟩
  · rintro ⟨rfl, he⟩
    simp [G, he]

theorem regular (a s : ℝ) (hc : c ≠ 0) : 0 < G a c s := by
  have hn : G a c s ≠ 0 := fun h => hc ((singular a c s).mp h).1
  exact lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hn)

theorem complete_square (a c s : ℝ) :
    (a^2 + c^2) * G a c s = ((a^2 + c^2) * s - a)^2 + c^2 := by
  unfold G
  ring

theorem at_center (a : ℝ) (hc : c ≠ 0) : G a c (center a c) = c^2 / (a^2 + c^2) := by
  have hd : 0 < a^2 + c^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  rw [eq_div_iff hd.ne', mul_comm, complete_square, center, mul_div_cancel₀ _ hd.ne']
  ring

theorem least (a : ℝ) (hc : c ≠ 0) (hs : s ≠ center a c) :
    G a c (center a c) < G a c s := by
  have hd : 0 < a^2 + c^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  have h : (a^2 + c^2)*s - a ≠ 0 := by
    intro e
    exact hs ((eq_div_iff hd.ne').mpr (by rw [mul_comm]; exact sub_eq_zero.mp e))
  rw [at_center a hc, div_lt_iff₀ hd, mul_comm, complete_square]
  exact lt_add_of_pos_left _ (sq_pos_of_ne_zero h)

theorem extremum (a : ℝ) (hc : c ≠ 0) (hs : s ≠ center a c) :
    K a c (center a c) < K a c s ∧ |K a c s| < |K a c (center a c)| := by
  have he : K a c (center a c) < K a c s := by
    have hl := (sq_lt_sq₀ (regular a (center a c) hc).le (regular a s hc).le).mpr (least a hc hs)
    unfold K
    rw [neg_div, neg_div]
    exact neg_lt_neg (div_lt_div_of_pos_left (sq_pos_of_ne_zero hc)
      (sq_pos_of_ne_zero (regular a _ hc).ne') hl)
  rw [abs_of_nonpos (nonpositive a c s), abs_of_nonpos (nonpositive a c (center a c))]
  exact ⟨he, neg_lt_neg he⟩

theorem center_value (a : ℝ) (hc : c ≠ 0) :
    K a c (center a c) = -(a^2 + c^2)^2 / c^2 := by
  have hd : 0 < a^2 + c^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  rw [K, at_center a hc]
  field_simp

theorem shift_denominator (a h : ℝ) (hc : c ≠ 0) :
    ((a - (a^2 + c^2)*h) / G a c h)^2 + (c / G a c h)^2 = (a^2 + c^2) / G a c h := by
  have hg := (regular a h hc).ne'
  rw [div_pow, div_pow, ← add_div, div_eq_div_iff (pow_ne_zero 2 hg) hg]
  have e := complete_square a c h
  linear_combination -(G a c h) * e

theorem shift (a h : ℝ) (hc : c ≠ 0) :
    let b := (a - (a^2 + c^2)*h) / G a c h
    let d := c / G a c h
    pitch b d = pitch a c ∧ center b d = center a c - h := by
  have hg := (regular a h hc).ne'
  have hd : 0 < a^2 + c^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  dsimp only [pitch, center]
  rw [shift_denominator a h hc]
  constructor
  · field_simp
  · field_simp

theorem numeric : K 0 1 0 = -1 ∧ K 0 1 1 = -(1/4) := by
  norm_num [K, G]

theorem helicoid (p s : ℝ) (hp : p ≠ 0) :
    K 0 (1/p) s = -(p^2) / (p^2 + s^2)^2 := by
  have hd : 0 < p^2 + s^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)
  have e : G 0 (1/p) s = (p^2 + s^2) / p^2 := by
    unfold G
    field_simp
    ring
  rw [K, e]
  field_simp

end RuledSurface
