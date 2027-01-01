/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing from an equivariant bundle to its orbit space

The geometric estimates and the identifications of fundamental groups are proved
in the text. The last theorem uses the explicit multiplication laws on both groups.
-/

namespace RicciFlow.OrbitDescent

/-- A point outside the fixed space gives a new independent fixed direction
for its stabilizer modulo orbit tangents. This is the independence calculation. -/
theorem extra_direction {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w v u : V) (c : ℝ) (hw : w ≠ 0) (hv : inner ℝ w v = 0)
    (hu : inner ℝ w u = 0) (rel : c • w + v = u) : c = 0 := by
  have eq := congrArg (fun x ↦ inner ℝ w x) rel
  simp only [inner_add_right, real_inner_smul_right, hv, hu, add_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right (inner_self_ne_zero.mpr hw)

/-- One horizontal vector and its two parts under a shear of the vertical line. -/
theorem separate_vectors (s : ℝ) :
    ((-s : ℝ), (0 : ℝ)) + (s, 1) = (0, 1) ∧
    (-s)^2 + (0 : ℝ)^2 = s^2 ∧ s^2 + 1^2 = s^2 + 1 := by
  simp

/-- Bound the three contributions to the second fundamental form after adding
the rotation directions. The sizes of the two adjusted vectors are x and y. -/
theorem bending {V : Type*} [NormedAddCommGroup V] (u v w : V)
    (C a b x y : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (h₁ : x ≤ 1 + b) (h₂ : y ≤ 1 + b)
    (hu : ‖u‖ ≤ C * x * y) (hv : ‖v‖ ≤ a * x * b) (hw : ‖w‖ ≤ a * b) :
    ‖u + v + w‖ ≤ C * (1 + b)^2 + a * (1 + b) * b + a * b := by
  have hu' : ‖u‖ ≤ C * (1 + b)^2 := by
    rw [sq, ← mul_assoc]
    exact hu.trans ((mul_le_mul_of_nonneg_left h₂ (mul_nonneg hC hx)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hC) (by linarith)))
  have hv' := hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ ha) hb)
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hu' hv')) hw)

/-- Two reflections on the unfolded interval have distinct ordered products. -/
theorem reflections (t : ℝ) : -(2 - t) ≠ 2 - (-t) := by
  linarith

/-- The glide reverses both translations and its square restores both coordinates. -/
theorem glide_pair (x y z u v h : ℝ) :
    let T := fun (p : ℝ × ℝ × ℝ) ↦ (-p.1, -p.2.1, p.2.2 + h)
    T (x + u, y + v, z) = T (x, y, z) + (-u, -v, 0) ∧
    T (T (x, y, z)) = (x, y, z + 2 * h) := by
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Align the interval using a point whose image is within delta of zero. -/
theorem alignment (x p d r δ η : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (start : p ≤ δ) (approx : |(|x - p| - d)| ≤ δ) (radial : |d - r| ≤ η) :
    |x - r| ≤ 2 * δ + η := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp approx
  obtain ⟨h₃, h₄⟩ := abs_le.mp radial
  have h₅ : |x - p| ≤ x + p := abs_le.mpr (by constructor <;> linarith)
  exact abs_le.mpr (by constructor <;> linarith [le_abs_self (x - p)])

/-- Four bands give three homomorphisms on based loops. Only their underlying
functions and two one-sided implications are needed for the middle isomorphism. -/
theorem middle {A B C D : Type*} (f : A → B) (g : B → C) (h : C → D)
    (onto : Function.Surjective (g ∘ f)) (inj : Function.Injective (h ∘ g)) :
    Function.Bijective g := by
  constructor
  · intro a b e
    exact inj (congrArg h e)
  · intro c
    obtain ⟨a, ha⟩ := onto c
    exact ⟨f a, ha⟩

/-- Every additive map from the integer plane to the integers kills
some nonzero vector, including when both basis values vanish. -/
theorem plane_kernel (f : ℤ × ℤ →+ ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ f (x, y) = 0 := by
  by_cases e : f (1, 0) = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, e⟩
  refine ⟨f (0, 1), -f (1, 0), Or.inr (neg_ne_zero.mpr e), ?_⟩
  have split : (f (0, 1), -f (1, 0)) =
      f (0, 1) • ((1, 0) : ℤ × ℤ) + (-f (1, 0)) • ((0, 1) : ℤ × ℤ) := by
    ext <;> simp
  rw [split, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id]
  ring

/-- Any homomorphism from the two reversed translations and a glide to
the Klein bottle group kills a translation that does not commute with the glide. -/
theorem noncentral_kernel (φ : ℤ → ℤ → ℤ → ℤ × ℤ)
    (hom : ∀ x y k u v l : ℤ,
      φ (x + if k % 2 = 0 then u else -u) (y + if k % 2 = 0 then v else -v) (k + l) =
        ((φ x y k).1 + if (φ x y k).2 % 2 = 0 then (φ u v l).1 else -(φ u v l).1,
          (φ x y k).2 + (φ u v l).2)) :
    ∃ x y : ℤ, φ x y 0 = (0, 0) ∧ (x, y, (1 : ℤ)) ≠ (-x, -y, 1) := by
  have height (x y : ℤ) : (φ x y 0).2 = 0 := by
    have s (a b c u v l : ℤ) := congrArg Prod.snd (hom a b c u v l)
    have h₀ := s 0 0 0 0 0 0
    have h₁ := s x y 0 (-x) (-y) 0
    have h₂ := s 0 0 1 x y 0
    have h₃ := s (-x) (-y) 0 0 0 1
    simp at h₀ h₁ h₂ h₃
    omega
  have additive (x y u v : ℤ) : (φ (x + u) (y + v) 0).1 =
      (φ x y 0).1 + (φ u v 0).1 := by
    simpa [height] using congrArg Prod.fst (hom x y 0 u v 0)
  let f : ℤ × ℤ →+ ℤ :=
    { toFun := fun p ↦ (φ p.1 p.2 0).1
      map_zero' := by
        change (φ 0 0 0).1 = 0
        have eq := additive 0 0 0 0
        simpa using eq
      map_add' := fun p q ↦ additive p.1 p.2 q.1 q.2 }
  obtain ⟨x, y, ne, h⟩ := plane_kernel f
  refine ⟨x, y, Prod.ext h (height x y), ?_⟩
  intro eq
  simp only [Prod.mk.injEq] at eq
  omega

end RicciFlow.OrbitDescent
