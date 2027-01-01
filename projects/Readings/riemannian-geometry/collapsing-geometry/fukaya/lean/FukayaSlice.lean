/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A transverse slice for local motions

We use Euclidean coordinates for the flat family and a local chart for general motions.
The orbit triangle inequality uses a group action on the transverse space itself.
-/

namespace RicciFlow.FukayaSlice

def shift (b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1 + b, p.2.2)

def turn (b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-p.1, 2 * b - p.2.1, p.2.2)

/-- A conjugate half-turn fixes the displaced point and moves the origin. -/
theorem moving_half_turn (b : ℝ) (hb : b ≠ 0) :
    (∀ p, turn b p = shift b (turn 0 (shift (-b) p))) ∧
    (∀ p, turn b (turn b p) = p) ∧
    turn b (0, b, 0) = (0, b, 0) ∧ turn b (0, 0, 0) ≠ (0, 0, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    simp only [turn, shift, Prod.mk.injEq]
    exact ⟨trivial, by ring, trivial⟩
  · rintro ⟨x, y, z⟩
    simp only [turn, Prod.mk.injEq, neg_neg]
    exact ⟨trivial, by ring, trivial⟩
  · simp only [turn, Prod.mk.injEq, neg_zero]
    exact ⟨trivial, by ring, trivial⟩
  · intro he
    have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
    change 2 * b - 0 = 0 at hy
    exact hb (by linarith)

/-- Use chart uniqueness only at the two represented points of a slice return. -/
theorem slice_return {U V X : Type*} (F : U → V → X) (P : Set U) (D : Set V)
    (inj : Set.InjOn (fun z : U × V => F z.1 z.2) (P ×ˢ D))
    {o a : U} {v w : V} (ho : o ∈ P) (ha : a ∈ P) (hw : w ∈ D)
    (r : V → V) (hr : r v ∈ D) (s : X → X)
    (factor : s (F o v) = F a (r v)) (ret : s (F o v) = F o w) :
    a = o ∧ r v = w := by
  have same : (a, r v) = (o, w) := inj ⟨ha, hr⟩ ⟨ho, hw⟩ (factor.symm.trans ret)
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- The orthogonal residual gives the full squared cost of a different choice. -/
theorem transverse_energy {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] E) (z : E) (a₀ a : V)
    (orth : ∀ b, inner ℝ (z + T a₀) (T b) = 0) :
    ‖z + T a‖ ^ 2 = ‖z + T a₀‖ ^ 2 + ‖T (a - a₀)‖ ^ 2 := by
  have he : z + T a = (z + T a₀) + T (a - a₀) := by
    rw [map_sub, add_assoc, add_sub_cancel]
  rw [he, norm_add_sq_real, orth (a - a₀)]
  ring

/-- An injective orbit map makes this minimizing correction unique. -/
theorem unique_correction {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] E) (inj : Function.Injective T)
    (z : E) (a₀ a : V) (orth : ∀ b, inner ℝ (z + T a₀) (T b) = 0)
    (hle : ‖z + T a‖ ≤ ‖z + T a₀‖) : a = a₀ := by
  have eq := transverse_energy T z a₀ a orth
  have hz : ‖T (a - a₀)‖ = 0 := by
    nlinarith [norm_nonneg (z + T a), sq_nonneg ‖T (a - a₀)‖]
  apply sub_eq_zero.mp
  exact inj ((norm_eq_zero.mp hz).trans (map_zero T).symm)

/-- Complete the square in the speed for translation accompanied by rotation. -/
theorem screw_square (f c u a : ℝ) :
    f ^ 2 * (u + c * a) ^ 2 + a ^ 2 =
    f ^ 2 * u ^ 2 / (1 + (c * f) ^ 2) +
      (1 + (c * f) ^ 2) * (a + c * f ^ 2 * u / (1 + (c * f) ^ 2)) ^ 2 := by
  have h : 1 + (c * f) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (c * f)]
  field_simp
  ring

/-- The product of two minimizing isometries is a competitor for the outer pair. -/
theorem orbit_triangle {H X : Type*} [Group H] [MetricSpace X] [MulAction H X]
    (iso : ∀ (a : H) (v w : X), dist (a • v) (a • w) = dist v w)
    (D : X → X → ℝ) (lower : ∀ x y (h : H), D x y ≤ dist x (h • y))
    (attain : ∀ x y, ∃ h : H, D x y = dist x (h • y)) (x y z : X) :
    D x z ≤ D x y + D y z := by
  obtain ⟨g, hg⟩ := attain x y
  obtain ⟨h, hh⟩ := attain y z
  rw [hg, hh]
  calc
    D x z ≤ dist x ((g * h) • z) := lower x z (g * h)
    _ = dist x (g • (h • z)) := by rw [mul_smul]
    _ ≤ dist x (g • y) + dist (g • y) (g • (h • z)) := dist_triangle _ _ _
    _ = dist x (g • y) + dist y (h • z) := by rw [iso]

/-- Global affine formulas whose restrictions give the flat limiting family on the half-ball. -/
def FlatReturn (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ s u v : ℝ, (s = 1 ∨ s = -1) ∧ u ^ 2 + v ^ 2 ≤ (1 / 2 : ℝ) ^ 2 ∧
    ∀ p, g p = (s * p.1, s * p.2.1 + u, p.2.2 + v)

/-- The sign and the image of the center determine all fixing motions in the flat family. -/
theorem flat_stabilizer (x y z : ℝ) (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    FlatReturn g ∧ g (x, y, z) = (x, y, z) ↔
      g = id ∨ (x = 0 ∧ (2 * y) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 ∧ g = turn y) := by
  constructor
  · rintro ⟨⟨s, u, v, hs, bound, hg⟩, fix⟩
    rw [hg] at fix
    simp only [Prod.mk.injEq] at fix
    obtain ⟨hx, hy, hz⟩ := fix
    have hv : v = 0 := by linarith
    subst v
    rcases hs with rfl | rfl
    · have hu : u = 0 := by linarith
      left
      funext p
      simp [hg, hu]
    · have hu : u = 2 * y := by linarith
      right
      refine ⟨by linarith, by simpa [hu] using bound, ?_⟩
      funext p
      simp [hg, hu, turn, sub_eq_add_neg, add_comm]
  · rintro (rfl | ⟨rfl, bound, rfl⟩)
    · refine ⟨⟨1, 0, 0, Or.inl rfl, by norm_num, ?_⟩, rfl⟩
      intro p
      simp
    · refine ⟨⟨-1, 2 * y, 0, Or.inr rfl, by simpa using bound, ?_⟩, ?_⟩
      · intro p
        simp [turn, sub_eq_add_neg, add_comm]
      · simp only [turn, Prod.mk.injEq, neg_zero]
        exact ⟨trivial, by ring, trivial⟩

/-- No positive radius inside the half-ball forces inclusion in the stabilizer of zero. -/
theorem flat_no_stabilizer_radius :
    ¬ ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 < r ^ 2 →
        ∀ g, FlatReturn g → g (x, y, z) = (x, y, z) → g (0, 0, 0) = (0, 0, 0) := by
  rintro ⟨r, hr, half, inclusion⟩
  have near : (0 : ℝ) ^ 2 + (r / 2) ^ 2 + 0 ^ 2 < r ^ 2 := by
    nlinarith [mul_pos hr hr]
  have bound : (2 * (r / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
  have h := (flat_stabilizer 0 (r / 2) 0 (turn (r / 2))).mpr
    (Or.inr ⟨rfl, bound, rfl⟩)
  have moved := (moving_half_turn (r / 2) (by linarith)).2.2.2
  exact moved (inclusion 0 (r / 2) 0 near _ h.1 h.2)

end RicciFlow.FukayaSlice
