import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Star

section
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-! # The smooth covers and unit tangent frames of a triangle orbifold

A regular point on the rim of the local disk above a cone of order q has
exactly q preimages there. We use the actual circle power map for this local
count. The two faces and three edges are the two triangles of the doubled
(2,3,7) triangle. The frame action uses the complex derivative of the actual
Möbius transformation on the upper half-plane.
-/

set_option autoImplicit false
noncomputable section

open Function
open scoped MatrixGroups UpperHalfPlane
namespace RicciFlow.Geometrization.TriangleOrbifold

/-- Preimages of an ordinary point of the bounding circle in the union of
the disks about the distinct vertices lying over one cone point. -/
def RimLifts (V : Type*) (n : ℕ) (b : Circle) :=
  {p : V × Circle // p.2 ^ n = b}

/-- Whatever point on the ordinary rim we mark, each disk contributes
exactly n preimages. The label in V records its central vertex. -/
theorem rim_lift_count (V : Type*) [Finite V] (n : ℕ) [NeZero n] (b : Circle) :
    Nat.card (RimLifts V n b) = Nat.card V * n := by
  obtain ⟨r, hr⟩ := (Circle.isQuotientCoveringMap_npow n).surjective b
  change r ^ n = b at hr
  let encode (z : Circle) (hz : z ^ n = b) : rootsOfUnity n Circle :=
    rootsOfUnity.mkOfPowEq (z / r) (by simp [div_pow, hz, hr])
  let decode (a : rootsOfUnity n Circle) : Circle := a.val.val * r
  have hdecode (a : rootsOfUnity n Circle) : decode a ^ n = b := by
    have ha : a.val.val ^ n = 1 := (mem_rootsOfUnity' n a.val).mp a.property
    simp [decode, mul_pow, ha, hr]
  let eqv : RimLifts V n b ≃ V × rootsOfUnity n Circle := {
    toFun z := (z.val.1, encode z.val.2 z.property)
    invFun p := ⟨(p.1, decode p.2), hdecode p.2⟩
    left_inv z := by apply Subtype.ext; exact Prod.ext rfl (div_mul_cancel _ _)
    right_inv p := by
      refine Prod.ext rfl ?_
      apply Subtype.ext
      apply Units.ext
      change (p.2.val.val * r) / r = p.2.val.val
      simp }
  exact (Nat.card_congr eqv).trans
    ((Nat.card_prod _ _).trans (congrArg (Nat.card V * ·)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity Circle n)))

/-- The orbit of each ordinary sector about an order-three vertex produces
three sheets around its single marked center. -/
theorem three_rim_lifts_per_vertex (V : Type*) [Finite V] (b : Circle) :
    Nat.card (RimLifts V 3 b) = 3 * Nat.card V := by
  rw [rim_lift_count, Nat.mul_comm]

/-- Integer Euler count for the surface cover: the number of vertices
is the sum of the three actual counts, and there are 3d edges and 2d faces. -/
theorem triangle_cover_euler (V₂ V₃ V₇ : Type*) [Finite V₂] [Finite V₃] [Finite V₇]
    (d : ℕ) (h₂ : Nat.card (RimLifts V₂ 2 1) = d)
    (h₃ : Nat.card (RimLifts V₃ 3 1) = d) (h₇ : Nat.card (RimLifts V₇ 7 1) = d) :
    42 * ((Nat.card V₂ : ℤ) + Nat.card V₃ + Nat.card V₇ - 3 * d + 2 * d) = -(d : ℤ) := by
  rw [rim_lift_count] at h₂ h₃ h₇
  omega

/-- A surface of zero Euler characteristic cannot have positive degree with
these local cone and ordinary face and edge data. -/
theorem no_torus_cell_count (V₂ V₃ V₇ : Type*) [Finite V₂] [Finite V₃] [Finite V₇]
    (d : ℕ) (hd : 0 < d) (h₂ : Nat.card (RimLifts V₂ 2 1) = d)
    (h₃ : Nat.card (RimLifts V₃ 3 1) = d) (h₇ : Nat.card (RimLifts V₇ 7 1) = d) :
    (Nat.card V₂ : ℤ) + Nat.card V₃ + Nat.card V₇ - 3 * d + 2 * d < 0 := by
  have h := triangle_cover_euler V₂ V₃ V₇ d h₂ h₃ h₇
  omega

/-- The hyperbolic isometry acts on a tangent vector by its complex derivative. -/
def frameDerivative (g : SL(2, ℝ)) (z : ℍ) : ℂ :=
  deriv (fun w : ℂ => (↑(g • UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ)

theorem frame_derivative_eq (g : SL(2, ℝ)) (z : ℍ) :
    frameDerivative g z = 1 / ((g 1 0 : ℂ) * z + g 1 1) ^ 2 := by
  unfold frameDerivative
  change deriv (fun w : ℂ => (↑((Matrix.SpecialLinearGroup.mapGL ℝ g) •
    UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) = _
  rw [UpperHalfPlane.deriv_smul (by simp)]
  simp [UpperHalfPlane.denom]

private theorem frame_entries (g : SL(2, ℝ)) (hbase : g • UpperHalfPlane.I = UpperHalfPlane.I)
    (hderiv : frameDerivative g UpperHalfPlane.I = 1) :
    g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 0 0 = g 1 1 ∧ (g 1 1 = 1 ∨ g 1 1 = -1) := by
  let c : ℂ := (g 1 0 : ℂ) * Complex.I + (g 1 1 : ℂ)
  have hc : c ^ 2 = 1 := by
    have h := (frame_derivative_eq g UpperHalfPlane.I).symm.trans hderiv
    change 1 / c ^ 2 = 1 at h
    simpa using congrArg Inv.inv h
  have hr : c = 1 ∨ c = -1 := by
    have h : (c - 1) * (c + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hc0 : g 1 0 = 0 := by
    rcases hr with h | h <;> simpa [c] using congrArg Complex.im h
  have hd : g 1 1 = 1 ∨ g 1 1 = -1 := by
    rcases hr with h | h
    · exact Or.inl (by simpa [c] using congrArg Complex.re h)
    · exact Or.inr (by simpa [c] using congrArg Complex.re h)
  have nonzero : c ≠ 0 := fun h => by simp [h] at hc
  have base := congrArg (fun u : ℍ => (u : ℂ)) hbase
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at base
  change ((g 0 0 : ℂ) * Complex.I + (g 0 1 : ℂ)) / c = Complex.I at base
  have eq := (div_eq_iff nonzero).mp base
  exact ⟨by simpa [c, hc0] using congrArg Complex.re eq, hc0,
    by simpa [c, hc0] using congrArg Complex.im eq, hd⟩

/-- The two matrices giving the identity in PSL₂ are exactly the possible
matrices fixing the reference point i and its unit eastward tangent vector. -/
theorem frame_stabilizer (g : SL(2, ℝ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ∧ frameDerivative g UpperHalfPlane.I = 1 ↔
      g = 1 ∨ g = -1 := by
  constructor
  · rintro ⟨hb, hv⟩
    obtain ⟨hb₀, hc₀, ha, hd | hd⟩ := frame_entries g hb hv
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb₀, hc₀, hd]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb₀, hc₀, hd]
  · rintro (rfl | rfl)
    · simp [frame_derivative_eq]
    · constructor
      · apply UpperHalfPlane.ext
        simp [UpperHalfPlane.coe_specialLinearGroup_apply]
      · simp [frame_derivative_eq]

private def spin (a : Circle) : SL(2, ℝ) :=
  ⟨!![(a : ℂ).re, -(a : ℂ).im; (a : ℂ).im, (a : ℂ).re], by
    have h := Complex.normSq_eq_norm_sq (a : ℂ)
    rw [Complex.normSq_apply, Circle.norm_coe, one_pow] at h
    simpa [Matrix.det_fin_two, sub_neg_eq_add] using h⟩

private theorem spin_denom (a : Circle) :
    (((spin a) 1 0 : ℂ) * Complex.I + (spin a) 1 1) = (a : ℂ) := by
  change ((a : ℂ).im : ℂ) * Complex.I + (a : ℂ).re = (a : ℂ)
  rw [add_comm, Complex.re_add_im]

private theorem spin_base (a : Circle) : spin a • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change (((a : ℂ).re : ℂ) * Complex.I + (-(a : ℂ).im : ℝ)) /
    (((spin a) 1 0 : ℂ) * Complex.I + (spin a) 1 1) = Complex.I
  rw [spin_denom, div_eq_iff (Circle.coe_ne_zero a)]
  apply Complex.ext <;> simp

private theorem place_frame (z : ℍ) (a : Circle) :
    (z.toSL2R * spin a) • UpperHalfPlane.I = z ∧
    frameDerivative (z.toSL2R * spin a) UpperHalfPlane.I = (z.im : ℂ) / (a : ℂ) ^ 2 := by
  refine ⟨by rw [mul_smul, spin_base, UpperHalfPlane.toSL2R_smul_I], ?_⟩
  rw [frame_derivative_eq]
  have nonzero : (↑(Real.sqrt z.im) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr z.im_pos)
  have hs : (↑(Real.sqrt z.im) : ℂ) ^ 2 = (z.im : ℂ) := by
    exact_mod_cast Real.sq_sqrt z.im_pos.le
  have row (j : Fin 2) : (z.toSL2R * spin a) 1 j = (1 / √z.im) * (spin a) 1 j := by
    change (z.toSL2R.val * (spin a).val) 1 j = _
    simp [UpperHalfPlane.toSL2R, Matrix.mul_apply, Fin.sum_univ_two]
  change 1 / (((z.toSL2R * spin a) 1 0 : ℂ) * Complex.I +
    ((z.toSL2R * spin a) 1 1 : ℂ)) ^ 2 = _
  rw [row, row]
  push_cast
  rw [mul_assoc, ← mul_add, spin_denom]
  field_simp [nonzero, Circle.coe_ne_zero]
  exact hs

/-- Every unit tangent frame is reached. In the metric |dz| / Im(z), the
Euclidean representative of a unit tangent at z has norm Im(z). -/
theorem every_unit_frame (z : ℍ) (v : ℂ) (unit : ‖v‖ = z.im) :
    ∃ g : SL(2, ℝ), g • UpperHalfPlane.I = z ∧ frameDerivative g UpperHalfPlane.I = v := by
  let t : Circle := ⟨v / (z.im : ℂ), mem_sphere_zero_iff_norm.mpr (by
    simp [unit, Real.norm_eq_abs, abs_of_pos z.im_pos, z.im_pos.ne'])⟩
  obtain ⟨a, ha⟩ := (Circle.isQuotientCoveringMap_npow 2).surjective t⁻¹
  change a ^ 2 = t⁻¹ at ha
  have ha' : (a : ℂ) ^ 2 = (t : ℂ)⁻¹ := by
    simpa only [Circle.coe_pow, Circle.coe_inv] using congrArg (fun w : Circle => (w : ℂ)) ha
  refine ⟨z.toSL2R * spin a, (place_frame z a).1, ?_⟩
  rw [(place_frame z a).2, ha', div_inv_eq_mul]
  change (z.im : ℂ) * (v / z.im) = v
  field_simp [z.im_pos.ne']

end RicciFlow.Geometrization.TriangleOrbifold
end

section
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-! # The connection of a hyperbolic Seifert manifold

A finite deck group may reverse both the base and the fiber. The signed
average of a connection has the right parity and normalization. In the
upper half-plane frame the turning rate is dθ + dx/y. We verify its
transformation under actual Möbius maps, including differentiation of
the rotating unit frame.
-/

set_option autoImplicit false
noncomputable section

open Complex
open scoped MatrixGroups UpperHalfPlane ComplexConjugate
namespace RicciFlow.Geometrization.HyperbolicSeifertMetric

/-- Deck transformations act on tangent vectors; f is evaluation of a
one-form on such a vector. The sign is its fiber-orientation character. -/
def signedAverage {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    (sign : G →* ℝ) (f : X → ℝ) (x : X) : ℝ :=
  (∑ g : G, sign g * f (g • x)) / Fintype.card G

/-- The signed average changes by exactly the deck sign, and is one
on each unit vertical generator whose translated evaluations are the signs. -/
-- BEGIN READER signed_connection_descent
theorem signed_connection_descent {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    (sign : G →* ℝ) (invol : ∀ g, sign g ^ 2 = 1) (f : X → ℝ) :
    (∀ (h : G) (x : X), signedAverage sign f (h • x) = sign h * signedAverage sign f x) ∧
    (∀ v, (∀ g, f (g • v) = sign g) → signedAverage sign f v = 1) := by
  constructor
  · intro h x
    have term (g : G) :
        sign g * f (g • h • x) = sign h * (sign (g*h) * f ((g*h) • x)) := by
      rw [← mul_smul, map_mul]
      calc
        _ = sign g * f ((g * h) • x) * (sign h ^ 2) := by rw [invol, mul_one]
        _ = _ := by ring
    unfold signedAverage
    simp_rw [term]
    rw [← Finset.mul_sum, Function.Bijective.sum_comp (Group.mulRight_bijective h)
      (fun g => sign g * f (g • x)), mul_div_assoc]
  · intro v vertical
    unfold signedAverage
    simp_rw [vertical, ← pow_two, invol]
    simp [Fintype.card_ne_zero]
-- END READER signed_connection_descent

/-- The denominator of an orientation-preserving real Möbius map. -/
def denominator (g : SL(2, ℝ)) (z : ℂ) : ℂ := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)

private theorem denominator_ne (g : SL(2, ℝ)) (z : ℍ) : denominator g z ≠ 0 :=
  UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) z

/-- The phase by which a unit tangent is rotated in the upper half-plane frame. -/
def framePhase (g : SL(2, ℝ)) (z : ℂ) : ℂ := conj (denominator g z) / denominator g z

/-- The infinitesimal angular change of the rotating frame, obtained by
differentiating its actual circle phase along any base velocity v. -/
-- BEGIN READER frame_phase_derivative
theorem frame_phase_derivative (g : SL(2, ℝ)) (z : ℍ) (v : ℂ) :
    let s := (g 1 0 : ℂ) * v / denominator g z
    HasDerivAt (fun t : ℝ => framePhase g ((z : ℂ) + t • v))
      (framePhase g z * (conj s - s)) 0 := by
  let D := denominator g z
  let c := (g 1 0 : ℂ)
  have hD : D ≠ 0 := denominator_ne g z
  have path : HasDerivAt (fun t : ℝ => (z : ℂ) + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (z : ℂ)
  have linear : HasDerivAt (fun t : ℝ => denominator g ((z : ℂ) + t • v)) (c * v) 0 := by
    simpa [denominator, c] using (path.const_mul c).add_const (g 1 1 : ℂ)
  have hstar : conj D ≠ 0 := by simpa using hD
  have h := (linear.star.div linear (by simpa using hD)).congr_deriv
    (show (star (c * v) * denominator g ((z : ℂ) + (0 : ℝ) • v) -
      star (denominator g ((z : ℂ) + (0 : ℝ) • v)) * (c * v)) /
        denominator g ((z : ℂ) + (0 : ℝ) • v) ^ 2 =
      framePhase g z * (conj (c*v/D) - c*v/D) from by
       simp only [zero_smul, add_zero, framePhase, ← show denominator g z = D from rfl,
         Complex.star_def, map_div₀, map_mul] at *
       field_simp)
  exact h
-- END READER frame_phase_derivative

/-- Angular velocity of the vector in the moving orthonormal frame,
plus the instantaneous angular velocity of that frame along the base path. -/
def turning (z : ℍ) (v : ℂ) (angular : ℝ) : ℝ := angular + v.re / z.im

private theorem normalized_horizontal (g : SL(2, ℝ)) (z : ℍ) (v : ℂ) :
    (TriangleOrbifold.frameDerivative g z * v).re / (g • z).im =
      (framePhase g z * v).re / z.im := by
  let D := denominator g z
  have hD : D ≠ 0 := denominator_ne g z
  have hN := (Complex.normSq_pos.mpr hD).ne'
  have image : (g • z).im = z.im / Complex.normSq D := by
    change ((Matrix.SpecialLinearGroup.mapGL ℝ g) • z).im = _
    simpa [D, denominator, UpperHalfPlane.denom] using
      UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ g) z
  have prod : (TriangleOrbifold.frameDerivative g z * v) * (Complex.normSq D : ℂ) =
      framePhase g z * v := by
    rw [TriangleOrbifold.frame_derivative_eq]
    change 1 / D ^ 2 * v * (Complex.normSq D : ℂ) = conj D / D * v
    rw [Complex.normSq_eq_conj_mul_self]
    field_simp
  have real : (TriangleOrbifold.frameDerivative g z * v).re * Complex.normSq D =
      (framePhase g z * v).re := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      using congrArg Complex.re prod
  rw [image, ← real]
  field_simp [z.im_ne_zero]

/-- The turning one-form is exactly invariant under an oriented Möbius
isometry after subtracting the angular velocity of its rotating frame. -/
-- BEGIN READER mobius_turning
theorem mobius_turning (g : SL(2, ℝ)) (z : ℍ) (v : ℂ) (angular : ℝ) :
    turning (g • z) (TriangleOrbifold.frameDerivative g z * v)
        (angular - 2 * ((g 1 0 : ℂ) * v / denominator g z).im) = turning z v angular := by
  let D := denominator g z
  let c := (g 1 0 : ℝ)
  let s := (c : ℂ) * v / D
  have hD : D ≠ 0 := denominator_ne g z
  have him : D.im = c * z.im := by simp [D, denominator, c]
  have delta : conj D - D = (-2 : ℂ) * Complex.I * z.im * c := by
    apply Complex.ext <;> simp [him, Complex.mul_re, Complex.mul_im]
    ring
  have turn : framePhase g z * v - v = (-2 : ℂ) * Complex.I * z.im * s := by
    calc
      _ = (conj D - D) * v / D := by change conj D / D * v - v = _; field_simp
      _ = _ := by rw [delta]; simp only [s]; ring
  have real := congrArg Complex.re turn
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at real
  norm_num at real
  unfold turning
  rw [normalized_horizontal]
  change angular - 2 * s.im + (framePhase g z * v).re / z.im = _
  field_simp [z.im_ne_zero]
  rw [Complex.mul_re]
  linarith
-- END READER mobius_turning

/-- Squared speed in the upper half-plane coordinates on its unit tangent bundle. -/
def sasakiSpeedSq (z : ℍ) (v : ℂ) (angular : ℝ) : ℝ :=
  (‖v‖ / z.im) ^ 2 + (turning z v angular) ^ 2

/-- The actual differential of every oriented hyperbolic isometry,
with its corresponding angular velocity, preserves the full squared speed. -/
-- BEGIN READER mobius_sasaki_speed
theorem mobius_sasaki_speed (g : SL(2, ℝ)) (z : ℍ) (v : ℂ) (angular : ℝ) :
    sasakiSpeedSq (g • z) (TriangleOrbifold.frameDerivative g z * v)
        (angular - 2 * ((g 1 0 : ℂ) * v / denominator g z).im) =
      sasakiSpeedSq z v angular := by
  let D := denominator g z
  have hD : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr (denominator_ne g z)
  have image : (g • z).im = z.im / ‖D‖ ^ 2 := by
    change ((Matrix.SpecialLinearGroup.mapGL ℝ g) • z).im = _
    simpa [D, denominator, UpperHalfPlane.denom, Complex.normSq_eq_norm_sq] using
      UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ g) z
  unfold sasakiSpeedSq
  rw [mobius_turning, image, TriangleOrbifold.frame_derivative_eq]
  change (‖1 / D ^ 2 * v‖ / (z.im / ‖D‖ ^ 2)) ^ 2 + _ = _
  simp only [norm_mul, norm_div, norm_one, norm_pow]
  field_simp [z.im_ne_zero]
-- END READER mobius_sasaki_speed

/-- Reflection in the imaginary axis followed by hyperbolic translation
along it, expressed in the ordinary upper half-plane model. -/
def glide (a : ℝ) (ha : 1 < a) (z : ℍ) : ℍ :=
  ⟨-(a : ℂ) * conj (z : ℂ), by
    simpa only [neg_mul, neg_im, mul_im, ofReal_re, conj_im, UpperHalfPlane.coe_im,
      mul_neg, ofReal_im, conj_re, UpperHalfPlane.coe_re, zero_mul, add_zero, neg_neg]
      using mul_pos (show 0 < a by linarith) z.im_pos⟩

/-- An actual orientation-reversing glide is fixed-point free. Its real
differential on a velocity v is -a * conj(v); the turning rate changes sign
and the full squared speed is invariant when the angle is reflected. -/
-- BEGIN READER glide_reflection
theorem glide_reflection (a : ℝ) (ha : 1 < a) (z : ℍ) (v : ℂ) (angular : ℝ) :
    glide a ha z ≠ z ∧
    HasDerivAt (fun t : ℝ => -(a : ℂ) * conj ((z : ℂ) + t • v))
      (-(a : ℂ) * conj v) 0 ∧
    turning (glide a ha z) (-(a : ℂ) * conj v) (-angular) = -turning z v angular ∧
    sasakiSpeedSq (glide a ha z) (-(a : ℂ) * conj v) (-angular) =
      sasakiSpeedSq z v angular := by
  have ha' : 0 < a := by linarith
  have him : (glide a ha z).im = a * z.im := by
    change (-(a : ℂ) * conj (z : ℂ)).im = a * z.im
    simp [Complex.mul_im]
  have path : HasDerivAt (fun t : ℝ => (z : ℂ) + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (z : ℂ)
  have turn : turning (glide a ha z) (-(a : ℂ) * conj v) (-angular) =
      -turning z v angular := by
    simp [turning, him, Complex.mul_re]
    field_simp [ha'.ne', z.im_ne_zero]
    ring
  refine ⟨?_, path.star.const_mul (-(a : ℂ)), turn, ?_⟩
  · intro eq
    have := congrArg UpperHalfPlane.im eq
    rw [him] at this
    nlinarith [z.im_pos]
  · simp only [sasakiSpeedSq, turn, neg_sq, him, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha', Complex.norm_conj]
    field_simp [ha'.ne', z.im_ne_zero]
-- END READER glide_reflection

end RicciFlow.Geometrization.HyperbolicSeifertMetric
end

#print axioms RicciFlow.Geometrization.HyperbolicSeifertMetric.signed_connection_descent
#print axioms RicciFlow.Geometrization.HyperbolicSeifertMetric.frame_phase_derivative
#print axioms RicciFlow.Geometrization.HyperbolicSeifertMetric.mobius_turning
#print axioms RicciFlow.Geometrization.HyperbolicSeifertMetric.mobius_sasaki_speed
#print axioms RicciFlow.Geometrization.HyperbolicSeifertMetric.glide_reflection
