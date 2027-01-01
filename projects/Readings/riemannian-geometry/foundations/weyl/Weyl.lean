import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linter.Lint

/-!
# Weyl's estimate on a surface

The geometric inputs below are the two restrictions of the trace and
determinant, the trace definition of the scalar Laplacian, and a single
component of the Gauss and Codazzi commutation calculation.
The maximum principle and the determinant differentiation are proved here.
The ordered axes need only be chosen at one point at a time.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace WeylEstimate

/-- The second derivative at the center of a real parameter interval. -/
def second (f : ℝ → ℝ) : ℝ := deriv (deriv f) 0

/-- The local hypotheses used in the product rule at zero. -/
structure Twice (f : ℝ → ℝ) : Prop where
  first : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t
  next : DifferentiableAt ℝ (deriv f) 0

section Calculus

variable {a b c : ℝ → ℝ}

theorem second_product (ha : Twice a) (hb : Twice b) :
    second (a * b) =
      second a * b 0 + 2 * deriv a 0 * deriv b 0 + a 0 * second b := by
  have h : deriv (a * b) =ᶠ[𝓝 0] fun t => deriv a t * b t + a t * deriv b t := by
    filter_upwards [ha.first, hb.first] with t h₁ h₂
    exact (h₁.hasDerivAt.mul h₂.hasDerivAt).deriv
  have e := (ha.next.hasDerivAt.mul hb.first.self_of_nhds.hasDerivAt).add
    (ha.first.self_of_nhds.hasDerivAt.mul hb.next.hasDerivAt)
  unfold second
  rw [h.deriv_eq]
  exact e.deriv.trans (by ring)

theorem second_difference (ha : Twice a) (hb : Twice b) :
    second (a - b) = second a - second b := by
  have h : deriv (a - b) =ᶠ[𝓝 0] deriv a - deriv b := by
    filter_upwards [ha.first, hb.first] with t h₁ h₂
    exact (h₁.hasDerivAt.sub h₂.hasDerivAt).deriv
  exact h.deriv_eq.trans (ha.next.hasDerivAt.sub hb.next.hasDerivAt).deriv

theorem twice_product (ha : Twice a) (hb : Twice b) : Twice (a * b) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ha.first, hb.first] with t h₁ h₂
    exact h₁.mul h₂
  · have h : deriv (a * b) =ᶠ[𝓝 0] fun t => deriv a t * b t + a t * deriv b t := by
      filter_upwards [ha.first, hb.first] with t h₁ h₂
      exact (h₁.hasDerivAt.mul h₂.hasDerivAt).deriv
    exact ((ha.next.mul hb.first.self_of_nhds).add
      (ha.first.self_of_nhds.mul hb.next)).congr_of_eventuallyEq h

theorem maximum_test (m : IsLocalMax a 0) (h : ContinuousAt a 0) :
    second a ≤ 0 := by
  by_contra! hp
  have l := isLocalMin_of_deriv_deriv_pos hp m.deriv_eq_zero h
  have flat : a =ᶠ[𝓝 0] fun _ => a 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, a t ≤ a 0 from m,
      show ∀ᶠ t in 𝓝 0, a 0 ≤ a t from l] with t hi lo
    exact le_antisymm hi lo
  unfold second at hp
  rw [flat.deriv.deriv_eq] at hp
  simp at hp

theorem trace_test (ha : Twice a) (hb : Twice b) (m : IsLocalMax (a + b) 0) :
    deriv a 0 + deriv b 0 = 0 ∧ second a + second b ≤ 0 := by
  have h : deriv (a + b) =ᶠ[𝓝 0] deriv a + deriv b := by
    filter_upwards [ha.first, hb.first] with t h₁ h₂
    exact (h₁.hasDerivAt.add h₂.hasDerivAt).deriv
  have eq : second (a + b) = second a + second b :=
    h.deriv_eq.trans (ha.next.hasDerivAt.add hb.next.hasDerivAt).deriv
  refine ⟨Eq.trans h.self_of_nhds.symm m.deriv_eq_zero, ?_⟩
  rw [← eq]
  exact maximum_test m
    (ha.first.self_of_nhds.continuousAt.add hb.first.self_of_nhds.continuousAt)

theorem determinant_test (ha : Twice a) (hb : Twice b) (hc : Twice c)
    (off : c 0 = 0) (m : IsLocalMax (a + b) 0) :
    second (a * b - c * c) =
      b 0 * second a + a 0 * second b - 2 * ((deriv a 0) ^ 2 + (deriv c 0) ^ 2) := by
  have e := (trace_test ha hb m).1
  rw [second_difference (twice_product ha hb) (twice_product hc hc),
    second_product ha hb, second_product hc hc, off]
  linear_combination 2 * deriv a 0 * e

end Calculus

/-- Entries of the symmetric second form along one curve.
At zero the two diagonal entries are x and y. -/
structure Slice (x y : ℝ) where
  /-- First diagonal entry in a parallel frame. -/
  a : ℝ → ℝ
  /-- Second diagonal entry in that frame. -/
  b : ℝ → ℝ
  /-- Off-diagonal entry. The frame is principal at zero. -/
  c : ℝ → ℝ
  ha : Twice a
  hb : Twice b
  hc : Twice c
  left : a 0 = x
  right : b 0 = y
  off : c 0 = 0

/-- Restrict the given functions to the specified axis, only as germs. -/
structure Along {M : Type*} (p : M) (H K : M → ℝ) (x y : ℝ) extends Slice x y where
  /-- Only the germ at zero enters the derivatives. -/
  path : ℝ → M
  start : path 0 = p
  tr : H ∘ path =ᶠ[𝓝 0] a + b
  det : K ∘ path =ᶠ[𝓝 0] a * b - c * c

section Surface
variable {M : Type*} {p : M} {H K : M → ℝ} {x y : ℝ}

theorem center_values (u : Along p H K x y) : H p = x + y ∧ K p = x * y := by
  constructor
  · simpa only [Function.comp_apply, u.start, Pi.add_apply, u.left, u.right]
      using u.tr.self_of_nhds
  · simpa only [Function.comp_apply, u.start, Pi.sub_apply, Pi.mul_apply, u.left,
      u.right, u.off, zero_mul, sub_zero] using u.det.self_of_nhds

theorem trace_max (u : Along p H K x y) (top : ∀ q, H q ≤ H p) :
    IsLocalMax (u.a + u.b) 0 := by
  have e : H p = (u.a + u.b) 0 := by
    simpa only [Function.comp_apply, u.start] using u.tr.self_of_nhds
  show ∀ᶠ t in 𝓝 0, (u.a + u.b) t ≤ (u.a + u.b) 0
  filter_upwards [u.tr] with t ht
  rw [← ht, ← e]
  exact top _

theorem axis_formula (u : Along p H K x y) (top : ∀ q, H q ≤ H p) :
    second (K ∘ u.path) = y * second u.a + x * second u.b -
      2 * ((deriv u.a 0) ^ 2 + (deriv u.c 0) ^ 2) := by
  rw [show second (K ∘ u.path) = second (u.a * u.b - u.c * u.c)
        from u.det.deriv.deriv_eq,
    determinant_test u.ha u.hb u.hc u.off (trace_max u top), u.left, u.right]

/-- Two geodesic tests in principal directions.
The last identity is the mixed second-derivative commutation from Codazzi. -/
structure PrincipalData (p : M) (H K D : M → ℝ) where
  /-- First principal curvature at the center. -/
  k₁ : ℝ
  /-- Second principal curvature at the center. -/
  k₂ : ℝ
  first : 0 < k₁
  secondPos : 0 < k₂
  /-- Test along the first principal axis. -/
  u : Along p H K k₁ k₂
  /-- Test along the second principal axis. -/
  v : Along p H K k₁ k₂
  laplacian : D p = second (K ∘ u.path) + second (K ∘ v.path)
  commute : second v.a - second u.b = K p * (k₁ - k₂)

variable {D : M → ℝ}

theorem gap (s : PrincipalData p H K D) :
    H p ^ 2 - 4 * K p = (s.k₁ - s.k₂) ^ 2 := by
  rw [(center_values s.u).1, (center_values s.u).2]
  ring

theorem interchange (x y A B C E K : ℝ) (commute : C - B = K * (x - y)) :
    y * A + x * B + (y * C + x * E) =
      y * (A + B) + x * (C + E) - K * (x - y) ^ 2 := by
  linear_combination (y - x) * commute

theorem maximum_identity (s : PrincipalData p H K D) (top : ∀ q, H q ≤ H p) :
    D p + K p * (H p ^ 2 - 4 * K p) =
      s.k₂ * (second s.u.a + second s.u.b) + s.k₁ * (second s.v.a + second s.v.b) -
        2 * ((deriv s.u.a 0) ^ 2 + (deriv s.u.c 0) ^ 2 +
          (deriv s.v.a 0) ^ 2 + (deriv s.v.c 0) ^ 2) := by
  rw [s.laplacian, axis_formula s.u top, axis_formula s.v top, gap s]
  linear_combination interchange _ _ _ _ _ _ _ s.commute

theorem bound_at_maximum (s : PrincipalData p H K D) (top : ∀ q, H q ≤ H p) :
    H p ^ 2 ≤ 4 * K p - D p / K p := by
  have hk : 0 < K p := (center_values s.u).2.symm ▸ mul_pos s.first s.secondPos
  have ha := mul_nonpos_of_nonneg_of_nonpos s.secondPos.le
    (trace_test s.u.ha s.u.hb (trace_max s.u top)).2
  have hb := mul_nonpos_of_nonneg_of_nonpos s.first.le
    (trace_test s.v.ha s.v.hb (trace_max s.v top)).2
  have h := maximum_identity s top
  rw [le_sub_comm, div_le_iff₀ hk]
  nlinarith [sq_nonneg (deriv s.u.a 0), sq_nonneg (deriv s.u.c 0),
    sq_nonneg (deriv s.v.a 0), sq_nonneg (deriv s.v.c 0)]

theorem curvature_interval (m C x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (lower : m ≤ x * y) (upper : x + y ≤ C) :
    m / C ≤ x ∧ x ≤ C ∧ m / C ≤ y ∧ y ≤ C := by
  have h : 0 < C := lt_of_lt_of_le (add_pos hx hy) upper
  have X : x ≤ C := by linarith
  have Y : y ≤ C := by linarith
  refine ⟨(div_le_iff₀ h).2 (lower.trans (mul_le_mul_of_nonneg_left Y hx.le)), X, ?_, Y⟩
  rw [div_le_iff₀ h, mul_comm y C]
  exact lower.trans (mul_le_mul_of_nonneg_right X hy.le)

variable [TopologicalSpace M] [CompactSpace M] [Nonempty M]

theorem weyl (data : ∀ q, PrincipalData q H K D) (smooth : Continuous H) :
    ∃ p, (∀ q, H q ≤ H p) ∧ ∀ q, H q ^ 2 ≤ 4 * K p - D p / K p := by
  obtain ⟨p, _, maxH⟩ := isCompact_univ.exists_isMaxOn univ_nonempty smooth.continuousOn
  have top : ∀ q, H q ≤ H p := fun q => maxH (mem_univ q)
  refine ⟨p, top, fun q => ?_⟩
  have pos : 0 < H q := by
    rw [(center_values (data q).u).1]
    exact add_pos (data q).first (data q).secondPos
  exact (pow_le_pow_left₀ pos.le (top q) 2).trans (bound_at_maximum (data p) top)

theorem liebmann (data : ∀ q, PrincipalData q H K D) (smooth : Continuous H)
    (constant : ∀ q, K q = K p) (q : M) : (data q).k₁ = (data q).k₂ := by
  obtain ⟨m, _, bound⟩ := weyl data smooth
  have flat (γ : ℝ → M) : second (K ∘ γ) = 0 := by
    rw [show K ∘ γ = fun _ => K p from funext fun t => constant (γ t)]
    simp [second]
  have zero : D m = 0 := by rw [(data m).laplacian, flat, flat, add_zero]
  specialize bound q
  rw [zero, zero_div, sub_zero, constant m] at bound
  have e := gap (data q)
  rw [constant q] at e
  nlinarith [sq_nonneg ((data q).k₁ - (data q).k₂)]

end Surface

section Components

/-- Component m of R(eₖ,eᵢ)eⱼ in an orthonormal frame on a surface of curvature K. -/
def curvature (K : ℝ) (k i j m : Fin 2) : ℝ :=
  K * ((if i = j then 1 else 0) * (if k = m then 1 else 0) -
    (if k = j then 1 else 0) * (if i = m then 1 else 0))

theorem two_slots (K : ℝ) (h : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    (∑ k : Fin 2, ∑ m : Fin 2,
      (-(curvature K k i k m * h m j) - curvature K k i j m * h k m)) =
        K * (h i j + h j i - (if i = j then h 0 0 + h 1 1 else 0)) := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, curvature] <;> ring

theorem commutator_sum (K : ℝ) (h : Fin 2 → Fin 2 → ℝ)
    (symm : ∀ i j, h i j = h j i) (i j : Fin 2) :
    (∑ k : Fin 2, ∑ m : Fin 2,
      (-(curvature K k i k m * h m j) - curvature K k i j m * h k m)) =
        K * (2 * h i j - (if i = j then h 0 0 + h 1 1 else 0)) := by
  rw [two_slots, symm j i, two_mul]

theorem gauss_trace (a b c : ℝ) :
    2 * (a * b - c ^ 2) = (a + b) ^ 2 - (a ^ 2 + b ^ 2 + 2 * c ^ 2) := by
  ring

theorem cofactor (x y A B : ℝ) :
    (x + y) * (A + B) - (x * A + y * B) = y * A + x * B := by
  ring

theorem algebraic_contraction (x y : ℝ) :
    x * (2 * x - (x + y)) + y * (2 * y - (x + y)) =
      (x + y) ^ 2 - 4 * (x * y) := by
  ring

theorem reciprocal_pair (s : ℝ) (hs : 0 < s) :
    s * s⁻¹ = 1 ∧ (s + s⁻¹) ^ 2 - 4 = (s - s⁻¹) ^ 2 := by
  have e := mul_inv_cancel₀ hs.ne'
  exact ⟨e, by linear_combination 4 * e⟩

theorem focal_difference (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x⁻¹ - y⁻¹ = (y - x) / (x * y) := by
  have := hx.ne'
  have := hy.ne'
  field_simp

theorem spheroid_values (b Q : ℝ) (h : 0 < Q) :
    b / (Q * Real.sqrt Q) * (b / Real.sqrt Q) = b ^ 2 / Q ^ 2 := by
  rw [div_mul_div_comm, mul_assoc, Real.mul_self_sqrt h.le, sq, sq]

theorem spheroid_bound (b Q z : ℝ) (hb : 0 < b) (hQ : 0 < Q) :
    let c := b ^ 2 - 1
    let K := b ^ 2 / Q ^ 2
    let D := -4 * b ^ 2 * c * ((2 - 3*z) / Q ^ 4 - 7 * c * z * (1-z) / Q ^ 5)
    4 * K - D / K =
      4 * (b ^ 2 + c * (2 - 3*z)) / Q ^ 2 - 28 * c ^ 2 * z * (1-z) / Q ^ 3 := by
  dsimp
  field_simp
  ring

theorem ellipsoid_equator :
    (4 : ℝ) * (1 / 4) - (3 / 16) / (1 / 4) < (1 + 1 / 4) ^ 2 := by
  norm_num

end Components

end WeylEstimate
