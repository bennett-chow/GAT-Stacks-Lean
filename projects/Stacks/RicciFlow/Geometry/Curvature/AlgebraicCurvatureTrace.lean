/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Curvature.ConstantCurvature

/-! # Traces and sectional curvatures of an algebraic curvature tensor

Let `V` be a real inner product space and let `R(x, y, z, w)` be an *algebraic curvature
tensor* on `V` (`IsAlgebraicCurvatureTensor`): it is linear in each slot, skew in `(x, y)` and
in `(z, w)`, symmetric under exchange of the two pairs, and satisfies the first Bianchi identity
`R(x, y, z, w) + R(y, z, x, w) + R(z, x, y, w) = 0`. The sign convention is the one of the
pages: `R(x, y, z, w) = ⟨R(x, y) z, w⟩` with `R(X, Y) = [∇_X, ∇_Y] − ∇_[X,Y]`, so the
sectional curvature of the plane spanned by independent `x, y` is
`K(x, y) = R(x, y, y, x) / |x ∧ y|²`, `|x ∧ y|² = |x|²|y|² − ⟨x, y⟩²`.

For an orthonormal basis `e₁, …, eₙ` the Ricci tensor and scalar curvature are the traces
`Ric(x, y) = Σᵢ R(eᵢ, x, y, eᵢ)` and `scal = Σᵢ Ric(eᵢ, eᵢ)`. We prove:

1. `Ric(x, y)` does not depend on the orthonormal basis (`ricciTrace_eq_of_orthonormalBasis`).
   For a bilinear form `B`, `Σᵢ B(eᵢ, eᵢ) = Σⱼ B(fⱼ, fⱼ)` for any two orthonormal bases: expand
   `eᵢ = Σⱼ ⟨fⱼ, eᵢ⟩ fⱼ` in the first slot and resum `Σᵢ ⟨eᵢ, fⱼ⟩ eᵢ = fⱼ` in the second.
2. `Ric` is symmetric (`ricciTrace_symm`), by pair symmetry and the two skew-symmetries.
3. `scal` does not depend on the orthonormal basis (`scalarTrace_eq_of_orthonormalBasis`).
4. The sectional curvature determines the tensor (`eq_of_sectionalCurvature_eq`): if two
   algebraic curvature tensors have the same `K` on every plane, they are equal. The difference
   `D` is an algebraic curvature tensor with `D(x, y, y, x) = 0` for all `x, y`. Polarizing in
   `y` gives `D(x, y, z, x) = 0`; polarizing in `x` gives `D(x, y, z, w) = −D(w, y, z, x)`;
   then the first Bianchi identity becomes `3 D(x, y, z, w) = 0`
   (`eq_zero_of_apply_self_eq_zero`). The Bianchi identity is needed: on `ℝ⁴` the determinant
   `det(x, y, z, w)` has the other symmetries and vanishes on `(x, y, y, x)` but is not zero.
5. Consequently `R = R_κ` (the constant-curvature tensor of the base module) if and only if
   `K ≡ κ` (`eq_constCurvTensor_iff`).

Source: the Differential Geometry Stacks Project, `foundations/curvature-in-three-dimensions/`
and the Ricci-flow guide `riemann/` (ricciflow.org); planning entry `fnd-algebraic-curvature`.
The tensor, its traces and `K` are those of `RicciFlow.Geometry.ConstantCurvature`.
-/

namespace RicciFlow.Geometry.AlgebraicCurvature

open RicciFlow.Geometry.ConstantCurvature
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Linearity

variable {R : V → V → V → V → ℝ}

/-- An algebraic curvature tensor is additive in the second slot (skew-symmetry in the first
pair moves the slot to the first position). -/
theorem add_second (hR : IsAlgebraicCurvatureTensor R) (x y y' z w : V) :
    R x (y + y') z w = R x y z w + R x y' z w := by
  have h1 := hR.skew_left (y + y') x z w
  have h2 := hR.add_left y y' x z w
  have h3 := hR.skew_left y x z w
  have h4 := hR.skew_left y' x z w
  linarith

/-- An algebraic curvature tensor is homogeneous in the second slot. -/
theorem smul_second (hR : IsAlgebraicCurvatureTensor R) (a : ℝ) (x y z w : V) :
    R x (a • y) z w = a * R x y z w := by
  rw [hR.skew_left (a • y) x, hR.smul_left, hR.skew_left y x]
  ring

/-- An algebraic curvature tensor is additive in the third slot (pair symmetry moves the slot
to the first position). -/
theorem add_third (hR : IsAlgebraicCurvatureTensor R) (x y z z' w : V) :
    R x y (z + z') w = R x y z w + R x y z' w := by
  have h1 := hR.pair_symm (z + z') w x y
  have h2 := hR.add_left z z' w x y
  have h3 := hR.pair_symm z w x y
  have h4 := hR.pair_symm z' w x y
  linarith

/-- An algebraic curvature tensor is homogeneous in the third slot. -/
theorem smul_third (hR : IsAlgebraicCurvatureTensor R) (a : ℝ) (x y z w : V) :
    R x y (a • z) w = a * R x y z w := by
  rw [hR.pair_symm (a • z) w x y, hR.smul_left, hR.pair_symm z w x y]

/-- An algebraic curvature tensor is additive in the fourth slot (skew-symmetry in the last
pair moves the slot to the third position). -/
theorem add_fourth (hR : IsAlgebraicCurvatureTensor R) (x y z w w' : V) :
    R x y z (w + w') = R x y z w + R x y z w' := by
  have h1 := hR.skew_right x y (w + w') z
  have h2 := add_third hR x y w w' z
  have h3 := hR.skew_right x y w z
  have h4 := hR.skew_right x y w' z
  linarith

/-- An algebraic curvature tensor is homogeneous in the fourth slot. -/
theorem smul_fourth (hR : IsAlgebraicCurvatureTensor R) (a : ℝ) (x y z w : V) :
    R x y z (a • w) = a * R x y z w := by
  rw [hR.skew_right x y (a • w) z, smul_third hR, hR.skew_right x y w z]
  ring

end Linearity

/-- The trace `Σᵢ B(eᵢ, eᵢ)` of a bilinear form over an orthonormal basis does not depend on the
basis. Expand `eᵢ = Σⱼ ⟨fⱼ, eᵢ⟩ fⱼ` in the first slot, exchange the sums, and resum
`Σᵢ ⟨eᵢ, fⱼ⟩ eᵢ = fⱼ` in the second slot. -/
theorem sum_bilin_orthonormalBasis {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : OrthonormalBasis ι ℝ V) (f : OrthonormalBasis κ ℝ V) :
    ∑ i, B (e i) (e i) = ∑ j, B (f j) (f j) := by
  calc ∑ i, B (e i) (e i) = ∑ i, B (∑ j, ⟪f j, e i⟫ • f j) (e i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [f.sum_repr']
    _ = ∑ i, ∑ j, ⟪e i, f j⟫ * B (f j) (e i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          real_inner_comm]
    _ = ∑ j, B (f j) (∑ i, ⟪e i, f j⟫ • e i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ j, B (f j) (f j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [e.sum_repr']

/-- The bilinear form `(u, w) ↦ R(u, x, y, w)` whose trace is `Ric(x, y)`. Linearity in `u` is
the first-slot linearity of `R`; linearity in `w` is `add_fourth` and `smul_fourth`. -/
def ricciForm {R : V → V → V → V → ℝ} (hR : IsAlgebraicCurvatureTensor R) (x y : V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u w => R u x y w) (fun u u' w => hR.add_left u u' x y w)
    (fun a u w => by simp only [hR.smul_left, smul_eq_mul])
    (fun u w w' => add_fourth hR u x y w w')
    (fun a u w => by simp only [smul_fourth hR, smul_eq_mul])

/-- **The Ricci trace does not depend on the orthonormal basis.** For an algebraic curvature
tensor `R` and orthonormal bases `e, f` of `V`, `Σᵢ R(eᵢ, x, y, eᵢ) = Σⱼ R(fⱼ, x, y, fⱼ)`.
Only linearity of `R` in the first and fourth slots is used (`sum_bilin_orthonormalBasis`). -/
theorem ricciTrace_eq_of_orthonormalBasis {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R : V → V → V → V → ℝ} (hR : IsAlgebraicCurvatureTensor R)
    (e : OrthonormalBasis ι ℝ V) (f : OrthonormalBasis κ ℝ V) (x y : V) :
    ricciTrace R e x y = ricciTrace R f x y :=
  sum_bilin_orthonormalBasis (ricciForm hR x y) e f

/-- **The Ricci trace is symmetric:** `Ric(x, y) = Ric(y, x)`. Termwise,
`R(eᵢ, x, y, eᵢ) = R(y, eᵢ, eᵢ, x)` by pair symmetry, and the two skew-symmetries turn this into
`R(eᵢ, y, x, eᵢ)`. The first Bianchi identity is not used. -/
theorem ricciTrace_symm {ι : Type*} [Fintype ι] {R : V → V → V → V → ℝ}
    (hR : IsAlgebraicCurvatureTensor R) (e : OrthonormalBasis ι ℝ V) (x y : V) :
    ricciTrace R e x y = ricciTrace R e y x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := hR.pair_symm (e i) x y (e i)
  have h2 := hR.skew_left (e i) y (e i) x
  have h3 := hR.skew_right (e i) y x (e i)
  linarith

/-- The Ricci trace in a fixed orthonormal basis `f`, as a bilinear form `(x, y) ↦ Ric(x, y)`.
Linearity in `x` and `y` comes from linearity of `R` in its second and third slots. -/
noncomputable def ricciBilin {ι : Type*} [Fintype ι] {R : V → V → V → V → ℝ}
    (hR : IsAlgebraicCurvatureTensor R) (f : OrthonormalBasis ι ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ricciTrace R f x y)
    (fun x x' y => by
      simp only [ricciTrace, add_second hR, Finset.sum_add_distrib])
    (fun a x y => by
      simp only [ricciTrace, smul_second hR, smul_eq_mul, Finset.mul_sum])
    (fun x y y' => by
      simp only [ricciTrace, add_third hR, Finset.sum_add_distrib])
    (fun a x y => by
      simp only [ricciTrace, smul_third hR, smul_eq_mul, Finset.mul_sum])

/-- **The scalar curvature does not depend on the orthonormal basis.** For orthonormal bases
`e, f`, `Σᵢ Ric_e(eᵢ, eᵢ) = Σⱼ Ric_f(fⱼ, fⱼ)`: first replace `Ric_e` by `Ric_f`
(`ricciTrace_eq_of_orthonormalBasis`), then take the trace of the bilinear form `Ric_f` in
the two bases (`sum_bilin_orthonormalBasis`). -/
theorem scalarTrace_eq_of_orthonormalBasis {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R : V → V → V → V → ℝ} (hR : IsAlgebraicCurvatureTensor R)
    (e : OrthonormalBasis ι ℝ V) (f : OrthonormalBasis κ ℝ V) :
    scalarTrace R e = scalarTrace R f := by
  have h : ∀ i, ricciTrace R e (e i) (e i) = ricciBilin hR f (e i) (e i) := fun i =>
    ricciTrace_eq_of_orthonormalBasis hR e f (e i) (e i)
  simp only [scalarTrace, h]
  exact sum_bilin_orthonormalBasis (ricciBilin hR f) e f

/-- If `x, y` are linearly dependent then `R(x, y, y, x) = 0`. Write `s x + t y = 0` with
`(s, t) ≠ (0, 0)`. Then `s R(x, y, y, x) = R(s x, y, y, x) = −t R(y, y, y, x) = 0` and, by pair
symmetry, `t R(x, y, y, x) = t R(y, x, x, y) = 0`. -/
theorem apply_self_eq_zero_of_not_linearIndependent {R : V → V → V → V → ℝ}
    (hR : IsAlgebraicCurvatureTensor R) {x y : V} (h : ¬ LinearIndependent ℝ ![x, y]) :
    R x y y x = 0 := by
  have key : ∀ (s t : ℝ) (u v : V), s • u + t • v = 0 → s * R u v v u = 0 := by
    intro s t u v hst
    have e1 := hR.add_left (s • u) (t • v) v v u
    rw [hst] at e1
    have e0 : R 0 v v u = 0 := by
      have := hR.smul_left 0 0 v v u
      simpa using this
    have e2 := hR.smul_left s u v v u
    have e3 := hR.smul_left t v v v u
    have e4 : R v v v u = 0 := by
      have := hR.skew_left v v v u
      linarith
    rw [e4, mul_zero] at e3
    linarith
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, hne⟩ := h
  rcases eq_or_ne s 0 with hs | hs
  · have ht := hne hs
    have h2 := key t s y x (by rw [add_comm]; exact hst)
    rw [← hR.pair_symm y x x y] at h2
    exact (mul_eq_zero.mp h2).resolve_left ht
  · exact (mul_eq_zero.mp (key s t x y hst)).resolve_left hs

/-- **Polarization.** An algebraic curvature tensor `D` with `D(x, y, y, x) = 0` for all `x, y`
vanishes. Polarizing in `y` gives `D(x, y, z, x) = 0`; polarizing in `x` gives
`D(x, y, z, w) = −D(w, y, z, x)`, hence `D(a, b, c, d) = −D(a, c, b, d)`; the first Bianchi
identity then reads `3 D(x, y, z, w) = 0`. -/
theorem eq_zero_of_apply_self_eq_zero {D : V → V → V → V → ℝ}
    (hD : IsAlgebraicCurvatureTensor D) (h0 : ∀ x y, D x y y x = 0) (x y z w : V) :
    D x y z w = 0 := by
  have h1 : ∀ x y z, D x y z x = 0 := by
    intro x y z
    have := h0 x (y + z)
    rw [add_second hD, add_third hD, add_third hD] at this
    have a1 := hD.pair_symm y x x z
    have a2 := hD.skew_left x y x z
    have a3 := hD.skew_right x y z x
    linarith [h0 x y, h0 x z]
  have h2 : ∀ x y z w, D x y z w = -D w y z x := by
    intro x y z w
    have := h1 (x + w) y z
    rw [hD.add_left, add_fourth hD, add_fourth hD] at this
    linarith [h1 x y z, h1 w y z]
  have h3 : ∀ a b c d, D a b c d = -D a c b d := by
    intro a b c d
    have a1 := hD.pair_symm c d a b
    have a2 := hD.skew_left c d a b
    have a3 := hD.skew_right d c a b
    linarith [h2 d c b a]
  have b := hD.bianchi x y z w
  linarith [h3 y z x w, hD.skew_left x y z w, hD.skew_left x z y w, h3 x z y w]

/-- **The sectional curvature determines an algebraic curvature tensor.** If `R` and `R'` are
algebraic curvature tensors with `K_R(x, y) = K_{R'}(x, y)` for every linearly independent pair
`x, y`, then `R = R'`. Independence makes `|x ∧ y|² > 0`, so `R(x, y, y, x) = R'(x, y, y, x)`;
for dependent pairs both sides vanish. Then `eq_zero_of_apply_self_eq_zero` applies to
`R − R'`, which uses the first Bianchi identity of both tensors. -/
theorem eq_of_sectionalCurvature_eq {R R' : V → V → V → V → ℝ}
    (hR : IsAlgebraicCurvatureTensor R) (hR' : IsAlgebraicCurvatureTensor R')
    (hK : ∀ x y : V, LinearIndependent ℝ ![x, y] →
      sectionalCurvature R x y = sectionalCurvature R' x y) :
    R = R' := by
  set D : V → V → V → V → ℝ := fun x y z w => R x y z w - R' x y z w with hDdef
  have hD : IsAlgebraicCurvatureTensor D :=
    { add_left := fun x x' y z w => by simp only [hDdef, hR.add_left, hR'.add_left]; ring
      smul_left := fun a x y z w => by simp only [hDdef, hR.smul_left, hR'.smul_left]; ring
      skew_left := fun x y z w => by simp only [hDdef, hR.skew_left x y, hR'.skew_left x y]; ring
      skew_right := fun x y z w => by
        simp only [hDdef, hR.skew_right x y z, hR'.skew_right x y z]; ring
      pair_symm := fun x y z w => by simp only [hDdef, hR.pair_symm, hR'.pair_symm]
      bianchi := fun x y z w => by
        have := hR.bianchi x y z w
        have := hR'.bianchi x y z w
        simp only [hDdef]; linarith }
  have h0 : ∀ x y, D x y y x = 0 := by
    intro x y
    by_cases hxy : LinearIndependent ℝ ![x, y]
    · have hk := hK x y hxy
      have hpos := wedgeNormSq_pos hxy
      simp only [sectionalCurvature] at hk
      rw [div_left_inj' hpos.ne'] at hk
      simp only [hDdef, hk, sub_self]
    · simp only [hDdef, apply_self_eq_zero_of_not_linearIndependent hR hxy,
        apply_self_eq_zero_of_not_linearIndependent hR' hxy, sub_self]
  funext x y z w
  have := eq_zero_of_apply_self_eq_zero hD h0 x y z w
  simp only [hDdef] at this
  linarith

/-- **Constant sectional curvature.** An algebraic curvature tensor `R` equals the
constant-curvature tensor `R_κ(x, y, z, w) = κ (⟨x, w⟩⟨y, z⟩ − ⟨x, z⟩⟨y, w⟩)` if and only if
its sectional curvature is `κ` on every plane. The forward direction is
`sectionalCurvature_constCurvTensor`; the converse is `eq_of_sectionalCurvature_eq`, since `R_κ`
is an algebraic curvature tensor with `K ≡ κ`. -/
theorem eq_constCurvTensor_iff {R : V → V → V → V → ℝ} (hR : IsAlgebraicCurvatureTensor R)
    (k : ℝ) :
    R = constCurvTensor k ↔
      ∀ x y : V, LinearIndependent ℝ ![x, y] → sectionalCurvature R x y = k := by
  constructor
  · rintro rfl x y hxy
    exact sectionalCurvature_constCurvTensor k x y hxy
  · intro h
    exact eq_of_sectionalCurvature_eq hR (isAlgebraicCurvatureTensor_constCurvTensor k)
      fun x y hxy => by rw [h x y hxy, sectionalCurvature_constCurvTensor k x y hxy]

end RicciFlow.Geometry.AlgebraicCurvature
