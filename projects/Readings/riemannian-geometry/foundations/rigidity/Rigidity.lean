import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linter.Lint

/-!
# Infinitesimal rigidity in an oriented principal frame

The geometric inputs are the mixed derivative identities, positive support,
and the integral identity from Stokes. The integral argument is on an
arbitrary space with a measure positive on every nonempty open subset.
-/

noncomputable section
open Matrix MeasureTheory

namespace InfinitesimalRigidity

/-- Components in the frame consisting of two unit tangents and the unit normal. -/
abbrev Vec := Fin 3 → ℝ

/-- First unit tangent. -/
def e₁ : Vec := ![1, 0, 0]

/-- Second unit tangent. -/
def e₂ : Vec := ![0, 1, 0]

/-- Infinitesimal rotation taking the two tangent axes to the given velocities. -/
def rotation (u v : Vec) : Vec := ![v 2, -u 2, u 1]

theorem recover (u v : Vec) (h₁ : u 0 = 0) (h₂ : v 1 = 0) (h₃ : u 1 + v 0 = 0) :
    rotation u v ⨯₃ e₁ = u ∧ rotation u v ⨯₃ e₂ = v := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [cross_apply, rotation, e₁, e₂, h₁, h₂]
  linarith

theorem unique (w u v : Vec) (h₁ : w ⨯₃ e₁ = u) (h₂ : w ⨯₃ e₂ = v) :
    w = rotation u v := by
  rw [← h₁, ← h₂]
  funext i
  fin_cases i <;> simp [cross_apply, rotation, e₁, e₂]

theorem rigid_velocity (w : Vec) :
    (w ⨯₃ e₁) 0 = 0 ∧ (w ⨯₃ e₂) 1 = 0 ∧ (w ⨯₃ e₁) 1 + (w ⨯₃ e₂) 0 = 0 := by
  simp [cross_apply, e₁, e₂]

theorem cylinder_tangent (a : ℝ) :
    (Real.cos a) ^ 2 + (Real.sin a) ^ 2 = 1 := Real.cos_sq_add_sin_sq a

theorem flat_rotation (x : ℝ) : rotation ![0, 0, x] ![0, 0, 0] = ![0, -x, 0] := by
  funext i
  fin_cases i <;> simp [rotation]

theorem compatibility (u v : Vec) (eq : u ⨯₃ e₂ = v ⨯₃ e₁) :
    u 2 = 0 ∧ v 2 = 0 ∧ u 0 + v 1 = 0 := by
  have a := congrFun eq 0
  have b := congrFun eq 1
  have c := congrFun eq 2
  simp [cross_apply, e₁, e₂] at a b c
  exact ⟨a, b.symm, by linarith⟩

/-- Determinant of the tangential components, with u and v as columns. -/
def det (u v : Vec) : ℝ := u 0 * v 1 - u 1 * v 0

theorem square_identity (x y : ℝ) (u v : Vec) (tr : u 0 + v 1 = 0)
    (symm : x * v 0 = y * u 1) :
    x * det u v = -(x * (u 0) ^ 2 + y * (u 1) ^ 2) := by
  unfold det
  linear_combination x * u 0 * tr - u 1 * symm

theorem determinant_nonpos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (u v : Vec)
    (tr : u 0 + v 1 = 0) (symm : x * v 0 = y * u 1) : det u v ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ hx
  rw [square_identity x y u v tr symm]
  exact neg_nonpos.mpr (by positivity)

theorem zero_columns (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (u v : Vec)
    (a : u 2 = 0) (b : v 2 = 0) (tr : u 0 + v 1 = 0)
    (symm : x * v 0 = y * u 1) (zero : det u v = 0) : u = 0 ∧ v = 0 := by
  have eq := square_identity x y u v tr symm
  rw [zero, mul_zero] at eq
  have h₁ : 0 ≤ x * (u 0) ^ 2 := by positivity
  have h₂ : 0 ≤ y * (u 1) ^ 2 := by positivity
  have z₁ : u 0 = 0 := by
    by_contra ne
    have : 0 < x * (u 0) ^ 2 := mul_pos hx (sq_pos_of_ne_zero ne)
    linarith
  have z₂ : u 1 = 0 := by
    by_contra ne
    have : 0 < y * (u 1) ^ 2 := mul_pos hy (sq_pos_of_ne_zero ne)
    linarith
  have z₃ : v 0 = 0 := by
    rw [z₂, mul_zero] at symm
    exact (mul_eq_zero.mp symm).resolve_left hx.ne'
  have z₄ : v 1 = 0 := by linarith
  constructor <;> funext i <;> fin_cases i <;> simp [a, b, z₁, z₂, z₃, z₄]

theorem flat_exception :
    let u : Vec := ![0, 1, 0]
    let v : Vec := ![0, 0, 0]
    u ≠ 0 ∧ u ⨯₃ e₂ = v ⨯₃ e₁ ∧ v 0 = 0 * u 1 ∧ det u v = 0 := by
  dsimp
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · simpa using congrFun h 1
  · funext i
    fin_cases i <;> simp [cross_apply, e₁, e₂]
  · simp
  · simp [det]

theorem wedge (p w u v : Vec) (hu : u 2 = 0) (hv : v 2 = 0) :
    e₁ ⬝ᵥ (w ⨯₃ v) - e₂ ⬝ᵥ (w ⨯₃ u) +
        p ⬝ᵥ (u ⨯₃ v) - p ⬝ᵥ (v ⨯₃ u) =
      -(u 0 + v 1) * w 2 + 2 * p 2 * det u v := by
  simp [e₁, e₂, cross_apply, dotProduct, Fin.sum_univ_succ, det, hu, hv]
  ring

theorem zero_integrand {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (μ : Measure M) [Measure.IsOpenPosMeasure μ] (s d : M → ℝ)
    (sign : ∀ p, 0 < s p) (nonpos : ∀ p, d p ≤ 0)
    (cont : Continuous fun p => 2 * s p * d p)
    (int : Integrable (fun p => 2 * s p * d p) μ)
    (stokes : (∫ p, 2 * s p * d p ∂μ) = 0) (p : M) : d p = 0 := by
  by_contra h
  have nonneg : 0 ≤ fun q => -(2 * s q * d q) :=
    fun q => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (by norm_num) (sign q)).le (nonpos q))
  have ne : -(2 * s p * d p) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_pos (by norm_num) (sign p)).ne' h)
  have pos := integral_pos_of_integrable_nonneg_nonzero (x := p) cont.neg int.neg nonneg ne
  simp only [Pi.neg_apply, integral_neg, stokes, neg_zero, lt_self_iff_false] at pos

/-- Local components can be chosen separately at each point.
Only the invariant weighted determinant must be continuous. -/
structure LocalForm where
  /-- First principal curvature. -/
  x : ℝ
  /-- Second principal curvature. -/
  y : ℝ
  /-- Derivative of the rotation field along the first tangent axis. -/
  u : Vec
  /-- Derivative of the rotation field along the second tangent axis. -/
  v : Vec
  hx : 0 < x
  hy : 0 < y
  mixed : u ⨯₃ e₂ = v ⨯₃ e₁
  normal : x * v 0 = y * u 1

theorem rotation_derivative_zero {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (μ : Measure M) [Measure.IsOpenPosMeasure μ] (s : M → ℝ) (b : M → LocalForm)
    (sign : ∀ p, 0 < s p)
    (cont : Continuous fun p => 2 * s p * det (b p).u (b p).v)
    (int : Integrable (fun p => 2 * s p * det (b p).u (b p).v) μ)
    (stokes : (∫ p, 2 * s p * det (b p).u (b p).v ∂μ) = 0)
    (p : M) : (b p).u = 0 ∧ (b p).v = 0 := by
  have neg (q : M) : det (b q).u (b q).v ≤ 0 :=
    determinant_nonpos _ _ (b q).hx (b q).hy _ _
      (compatibility _ _ (b q).mixed).2.2 (b q).normal
  obtain ⟨a, c, tr⟩ := compatibility _ _ (b p).mixed
  exact zero_columns _ _ (b p).hx (b p).hy _ _ a c tr (b p).normal
    (zero_integrand μ s _ sign neg cont int stokes p)

end InfinitesimalRigidity
