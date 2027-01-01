/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Scalar comparison from quadratic curvature growth

These are scalar implications and a maximum argument on a topological space.
The curvature equations, normal estimate, product rules and second derivative
test on a Riemannian manifold are geometric inputs, not established here.
-/

namespace RicciFlow.Geometry.ShrinkerPinching

/-- Multiply the normal estimate by the squared length G before using
G = f - R. No division by G is needed, even at a critical point. -/
theorem normal_control {P Y Z G R f K : ℝ}
    (hf : 0 < f) (hP : 0 ≤ P) (hR : 0 ≤ R) (hY : 0 ≤ Y)
    (energy : G + R = f) (trace : R ^ 2 ≤ 4 * Y)
    (normal : G * P ^ 2 ≤ 8 * G * Y + 48 * Z) (growth : P ≤ K * f) :
    P ^ 2 ≤ (16 + 4 * K ^ 2) * Y + 96 * (Z / f) := by
  have h := mul_le_mul_of_nonneg_right growth (mul_nonneg hR hP)
  have t := mul_le_mul_of_nonneg_left trace (sq_nonneg K)
  have b : K * R * P ≤ P ^ 2 / 2 + 2 * K ^ 2 * Y := by
    linarith only [sq_nonneg (P - K * R), t]
  have c := mul_le_mul_of_nonneg_left b hf.le
  have d := mul_nonneg hR hY
  have m := congrArg (fun r : ℝ => r * P ^ 2) energy
  have n := congrArg (fun r : ℝ => r * Y) energy
  field_simp
  linarith only [m, n, c, d, h, normal]

/-- The quotient rule lower bound for (Δ_f - 1)(Y/f).
Here B is the gradient pairing of f and Y, dY denotes Δ_f Y. -/
theorem quotient_drift {P Y Z G B f K dY : ℝ}
    (hf : 2 ≤ f) (hg : 0 ≤ G) (hG : G ≤ f) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (pairing : B ^ 2 ≤ 4 * G * Y * Z)
    (growth : P ≤ K * f) (ricci : 2 * Y + 2 * Z - 4 * P * Y ≤ dY) :
    Z / f - 4 * K * Y ≤ dY / f - Y * (2 - f) / f ^ 2 +
      2 * Y * G / f ^ 3 - 2 * B / f ^ 2 - Y / f := by
  have fp : 0 < f := by linarith
  have cross : 2 * B * f ≤ Z * f ^ 2 + 4 * G * Y := by
    rcases hZ.eq_or_lt with hz | hz
    · rw [← hz] at pairing ⊢
      have hB : B = 0 := by nlinarith
      rw [hB]
      linarith only [mul_nonneg hg hY]
    apply le_of_mul_le_mul_left _ hz
    linarith only [pairing, sq_nonneg (Z * f - B)]
  have hcoef : 0 ≤ 2 * f ^ 2 - 2 * f - 2 * G := by
    nlinarith [mul_nonneg fp.le (sub_nonneg.mpr hf)]
  have t := mul_le_mul_of_nonneg_right growth hY
  field_simp
  linarith only [cross, mul_nonneg hcoef hY,
    mul_le_mul_of_nonneg_right t (sq_nonneg f),
    mul_le_mul_of_nonneg_right ricci (sq_nonneg f)]

/-- The lower bound for (Δ_f - 1)(P + 672 Y/f - A R).
The scalar drift equation contributes +2 A Y. -/
theorem comparison_drift {P Y Z f K A dP q : ℝ} (hY : 0 ≤ Y)
    (normal : P ^ 2 ≤ (16 + 4 * K ^ 2) * Y + 96 * (Z / f))
    (curvature : P - 6 * P ^ 2 ≤ dP)
    (quotient : Z / f - 4 * K * Y ≤ q)
    (coefficient : 7 * (16 + 4 * K ^ 2) + 4 * 672 * K ≤ 2 * A) :
    P ^ 2 ≤ dP - P + 672 * q + 2 * A * Y := by
  linarith only [normal, curvature, quotient, mul_le_mul_of_nonneg_right coefficient hY]

/-- If a function with at most linear growth in f is positive somewhere
outside the inner boundary, a quadratic penalty has a positive interior
maximum for some positive coefficient. No differentiability is used. -/
theorem exterior_contact {X : Type*} [TopologicalSpace X] {f u : X → ℝ} {C : ℝ}
    (cf : Continuous f) (cu : ContinuousOn u {x | 2 ≤ f x})
    (proper : ∀ b : ℝ, IsCompact {x | f x ≤ b})
    (growth : ∀ x, 2 ≤ f x → u x ≤ C * f x)
    (boundary : ∀ x, f x = 2 → u x ≤ 0)
    {p : X} (hp : 2 ≤ f p) (hu : 0 < u p) :
    ∃ (e : ℝ) (x : X), 0 < e ∧ 2 < f x ∧ 0 < u x - e * f x ^ 2 ∧
      IsLocalMax (fun y => u y - e * f y ^ 2) x := by
  have fp : 0 < f p := by linarith
  let e := u p / (2 * f p ^ 2)
  have he : 0 < e := div_pos hu (by positivity)
  let v := fun y => u y - e * f y ^ 2
  have vp : 0 < v p := by
    dsimp [v, e]
    field_simp
    linarith
  have inside (x : X) (hx : 2 ≤ f x) (hv : 0 < v x) : f x < C / e := by
    apply (lt_div_iff₀ he).2
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ f x by linarith)
    dsimp [v] at hv
    linarith only [hv, growth x hx]
  let s := {x | f x ≤ C / e} ∩ {x | 2 ≤ f x}
  have compact : IsCompact s := (proper _).inter_right (isClosed_le continuous_const cf)
  have cv : ContinuousOn v s :=
    (cu.mono Set.inter_subset_right).sub (continuous_const.mul (cf.pow 2)).continuousOn
  obtain ⟨x, hx, top⟩ := compact.exists_isMaxOn ⟨p, (inside p hp vp).le, hp⟩ cv
  have vx : 0 < v x := vp.trans_le (top (show p ∈ s from ⟨(inside p hp vp).le, hp⟩))
  have upper := inside x hx.2 vx
  have lower : 2 < f x := by
    refine lt_of_le_of_ne hx.2 fun eq => ?_
    have bad := boundary x eq.symm
    dsimp [v] at vx
    linarith only [vx, bad, mul_nonneg he.le (sq_nonneg (f x))]
  refine ⟨e, x, he, lower, vx, top.isLocalMax ?_⟩
  exact Filter.inter_mem (cf.continuousAt.eventually (ge_mem_nhds upper))
    (cf.continuousAt.eventually (le_mem_nhds lower))

/-- Conditional global comparison for positive scalar curvature. The scalar fields dP, dY
are the two drift Laplacians, B is the gradient pairing of f and Y.
The input at a local maximum is the second derivative test expanded
by the product rules and the drift equations for R and f. -/
theorem scalar_comparison {X : Type*} [TopologicalSpace X]
    {f P R Y G Z B dP dY : X → ℝ} {K : ℝ}
    (cf : Continuous f) (cP : Continuous P) (cR : Continuous R) (cY : Continuous Y)
    (proper : ∀ b : ℝ, IsCompact {x | f x ≤ b})
    (rpos : ∀ x, 0 < R x) (ynonneg : ∀ x, 0 ≤ Y x)
    (data : ∀ x, 2 ≤ f x →
      0 ≤ P x ∧ 0 ≤ G x ∧ 0 ≤ Z x ∧ G x + R x = f x ∧
      (R x) ^ 2 ≤ 4 * Y x ∧ Y x ≤ 4 * (P x) ^ 2 ∧ P x ≤ K * f x ∧
      G x * (P x) ^ 2 ≤ 8 * G x * Y x + 48 * Z x ∧
      (B x) ^ 2 ≤ 4 * G x * Y x * Z x ∧
      2 * Y x + 2 * Z x - 4 * P x * Y x ≤ dY x ∧
      (0 < P x → P x - 6 * (P x) ^ 2 ≤ dP x))
    (test : ∀ A e : ℝ, 0 < A → 0 < e → ∀ x, 2 < f x → 0 < P x →
      IsLocalMax (fun y => P y + 672 * (Y y / f y) - A * R y - e * (f y) ^ 2) x →
      dP x + 672 * (dY x / f x - Y x * (2 - f x) / (f x) ^ 2 +
        2 * Y x * G x / (f x) ^ 3 - 2 * B x / (f x) ^ 2) -
        A * (R x - 2 * Y x) - e * (2 * f x * (2 - f x) + 2 * G x) ≤ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, P x ≤ A * R x := by
  have cont : Continuous fun x => (P x + 336 * Y x) / R x :=
    (cP.add (continuous_const.mul cY)).div cR (fun x => (rpos x).ne')
  obtain ⟨b, hb⟩ := (proper 2).bddAbove_image cont.continuousOn
  let a₀ := (7 * (16 + 4 * K ^ 2) + 4 * 672 * K) / 2
  let A := max 1 (max a₀ b)
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have coefficient : 7 * (16 + 4 * K ^ 2) + 4 * 672 * K ≤ 2 * A := by
    have high : a₀ ≤ A := (le_max_left a₀ b).trans (le_max_right _ _)
    unfold a₀ at high
    linarith only [high]
  have core (x : X) (hx : f x ≤ 2) : P x + 336 * Y x ≤ A * R x := by
    apply (div_le_iff₀ (rpos x)).mp
    exact (hb ⟨x, hx, rfl⟩).trans ((le_max_right a₀ b).trans (le_max_right _ _))
  refine ⟨A, ha, fun p => ?_⟩
  by_cases low : f p ≤ 2
  · linarith only [core p low, ynonneg p]
  have hp : 2 ≤ f p := le_of_not_ge low
  let u := fun x => P x + 672 * (Y x / f x) - A * R x
  have cu : ContinuousOn u {x | 2 ≤ f x} := by
    have cf0 : ∀ x ∈ {x | 2 ≤ f x}, f x ≠ 0 :=
      fun x hx => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx)
    exact (cP.continuousOn.add (continuousOn_const.mul
      (cY.continuousOn.div cf.continuousOn cf0))).sub (continuous_const.mul cR).continuousOn
  have boundary (x : X) (hx : f x = 2) : u x ≤ 0 := by
    dsimp [u]
    rw [hx]
    linarith only [core x hx.le]
  have bound (x : X) (hx : 2 ≤ f x) : u x ≤ (K + 672 * 4 * K ^ 2) * f x := by
    obtain ⟨pp, _, _, _, _, yy, g, _⟩ := data x hx
    have y : Y x / f x ≤ 4 * K ^ 2 * f x := by
      apply (div_le_iff₀ (show 0 < f x by linarith)).2
      linarith only [yy, pow_le_pow_left₀ pp g 2]
    dsimp [u]
    linarith only [g, y, mul_nonneg ha.le (rpos x).le]
  by_contra! bad
  have start : 0 < u p := by
    have y := div_nonneg (ynonneg p) (show 0 ≤ f p by linarith)
    dsimp [u]
    linarith only [bad, y]
  obtain ⟨e, x, he, hx, pos, top⟩ := exterior_contact cf cu proper bound boundary hp start
  obtain ⟨pp, pg, pz, energy, tr, yy, g, n, pair, ry, rp⟩ := data x hx.le
  have pr := (rpos x).le
  have fp : 0 < f x := by linarith
  have py := ynonneg x
  dsimp [u] at pos
  have px : 0 < P x := by
    by_contra! h
    have yz : Y x = 0 := by nlinarith [le_antisymm h pp]
    rw [yz, zero_div] at pos
    linarith only [h, pos, mul_nonneg ha.le (rpos x).le, mul_nonneg he.le (sq_nonneg (f x))]
  have gf : G x ≤ f x := by linarith
  have h1 := normal_control fp pp pr py energy tr n g
  have h2 := quotient_drift hx.le pg gf py pz pair g ry
  have h3 := comparison_drift py h1 (rp px) h2 coefficient
  have pen : 2 * f x * (2 - f x) + 2 * G x ≤ (f x) ^ 2 := by
    nlinarith [mul_nonneg fp.le (sub_nonneg.mpr hx.le)]
  linarith only [pos, h3, sq_nonneg (P x), mul_le_mul_of_nonneg_left pen he.le,
    test A e ha he x hx px top]

end RicciFlow.Geometry.ShrinkerPinching
