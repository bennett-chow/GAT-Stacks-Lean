/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameDerivative
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Cotangent
/-!
# Actual smooth regularized coefficient-power tests

A finite smooth scalar array determines a positive smooth regularization
r=epsilon+sum u_a^2. Its real powers are genuine smooth functions. Exact
first-order chain and product rules give the nonlinear test pairing with
r ^ q u and its nonnegative extra term for q>=0. Finite Cauchy--Schwarz controls
the actual derivative of r^((q+1)/2) by (q+1)^2 r ^ q sum |D u_a|^2.
These pointwise facts use actual directional derivatives and remain valid
for an empty output family. No metric, measure, PDE, or analytic bound is assumed.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : Type*} [Fintype σ]

/-- Actual positive regularization of the squared norm of a finite smooth coefficient array. -/
def regularizedCoefficientNormSq (u : σ → C^∞⟮I, M; ℝ⟯) (ε : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ContMDiffMap.const ε + ∑ a, u a * u a

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp] theorem regularizedCoefficientNormSq_apply
    (u : σ → C^∞⟮I, M; ℝ⟯) (ε : ℝ) (x : M) :
    regularizedCoefficientNormSq u ε x = ε + ∑ a, (u a x) ^ 2 := by
  have hs (F : σ → C^∞⟮I, M; ℝ⟯) : (∑ a, F a) x = ∑ a, F a x :=
    _root_.map_sum (ContMDiffMap.evalRingHom x) F Finset.univ
  simp only [regularizedCoefficientNormSq, ContMDiffMap.coe_add, Pi.add_apply, hs,
    ContMDiffMap.coe_mul, Pi.mul_apply, pow_two]
  rfl

/-- Positive regularization makes every real power a genuine smooth function. -/
def regularizedCoefficientPower (u : σ → C^∞⟮I, M; ℝ⟯) (ε : ℝ) (hε : 0 < ε)
    (q : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => regularizedCoefficientNormSq u ε x ^ q, by
    intro x
    have hp : 0 < regularizedCoefficientNormSq u ε x := by
      rw [regularizedCoefficientNormSq_apply]
      exact add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun a _ => sq_nonneg _)
    exact (Real.contDiffAt_rpow_const_of_ne (p := q) hp.ne').comp_contMDiffAt
      (regularizedCoefficientNormSq u ε).contMDiff.contMDiffAt⟩

omit [FiniteDimensional ℝ E] in
private theorem derivative_mul (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f h : C^∞⟮I, M; ℝ⟯) (x : M) :
    directionalDerivative Y (f * h) x =
      directionalDerivative Y f x * h x + f x * directionalDerivative Y h x := by
  change mvfderiv I (fun y => f y * h y) x (Y x) = _
  rw [mvfderiv_mul_apply f.mdifferentiableAt h.mdifferentiableAt]
  change f x * directionalDerivative Y h x + h x * directionalDerivative Y f x = _
  ring

omit [FiniteDimensional ℝ E] in
private theorem derivative_normSq (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : σ → C^∞⟮I, M; ℝ⟯) (ε : ℝ) (x : M) :
    directionalDerivative Y (regularizedCoefficientNormSq u ε) x =
      2 * ∑ a, u a x * directionalDerivative Y (u a) x := by
  have he : (regularizedCoefficientNormSq u ε : M → ℝ) =
      fun y => ε + ∑ a, (u a * u a) y := by
    funext y
    change ε + (∑ a, u a * u a) y = _
    rw [show (∑ a, u a * u a) y = ∑ a, (u a * u a) y from
      _root_.map_sum (ContMDiffMap.evalRingHom y) _ Finset.univ]
  change mvfderiv I (regularizedCoefficientNormSq u ε) x (Y x) = _
  have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => ∑ a, (u a * u a) y) x := by
    have hm : MDifferentiableAt I 𝓘(ℝ, ℝ) (∑ a, (u a * u a : M → ℝ)) x :=
      MDifferentiableAt.sum (fun a _ => (u a * u a).mdifferentiableAt)
    convert hm using 1
    ext y
    simp only [Finset.sum_apply, ContMDiffMap.coe_mul]
  rw [he, mvfderiv_fun_add mdifferentiableAt_const hmd, mvfderiv_const]
  simp only [zero_add]
  rw [mvfderiv_finset_sum_apply_at Finset.univ _ (Y x)
    (fun a _ => (u a * u a).mdifferentiableAt)]
  change (∑ a, directionalDerivative Y (u a * u a) x) = _
  simp only [derivative_mul]
  simp_rw [mul_comm (directionalDerivative Y _ x)]
  rw [Finset.sum_add_distrib]
  ring

omit [FiniteDimensional ℝ E] in
/-- Exact directional derivative of the smooth regularized power. -/
theorem directionalDerivative_regularizedCoefficientPower
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : σ → C^∞⟮I, M; ℝ⟯) (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) :
    directionalDerivative Y (regularizedCoefficientPower u ε hε q) x =
      2 * q * (regularizedCoefficientNormSq u ε x) ^ (q - 1) *
        ∑ a, u a x * directionalDerivative Y (u a) x := by
  change mvfderiv I (fun y => regularizedCoefficientNormSq u ε y ^ q) x (Y x) = _
  have hp : 0 < regularizedCoefficientNormSq u ε x := by
    rw [regularizedCoefficientNormSq_apply]
    exact add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun a _ => sq_nonneg _)
  rw [mvfderiv_rpow q (Y x) (regularizedCoefficientNormSq u ε).mdifferentiableAt hp]
  change q * regularizedCoefficientNormSq u ε x ^ (q - 1) *
    directionalDerivative Y (regularizedCoefficientNormSq u ε) x = _
  rw [derivative_normSq]
  ring

omit [FiniteDimensional ℝ E] in
/-- The true nonlinear test has a nonnegative additional principal term. -/
theorem weightedCoefficientDerivative_pairing
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : σ → C^∞⟮I, M; ℝ⟯) (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) :
    ∑ a, directionalDerivative Y (u a) x *
      directionalDerivative Y (regularizedCoefficientPower u ε hε q * u a) x =
      (regularizedCoefficientNormSq u ε x) ^ q *
        ∑ a, (directionalDerivative Y (u a) x) ^ 2 +
      2 * q * (regularizedCoefficientNormSq u ε x) ^ (q - 1) *
        (∑ a, u a x * directionalDerivative Y (u a) x) ^ 2 := by
  simp only [derivative_mul, directionalDerivative_regularizedCoefficientPower]
  change (∑ a, directionalDerivative Y (u a) x *
      (2 * q * regularizedCoefficientNormSq u ε x ^ (q - 1) *
        (∑ b, u b x * directionalDerivative Y (u b) x) * u a x +
      regularizedCoefficientNormSq u ε x ^ q * directionalDerivative Y (u a) x)) = _
  simp only [mul_add, Finset.sum_add_distrib]
  have h₁ : (∑ a, directionalDerivative Y (u a) x *
      (2 * q * regularizedCoefficientNormSq u ε x ^ (q - 1) *
        (∑ b, u b x * directionalDerivative Y (u b) x) * u a x)) =
      2 * q * regularizedCoefficientNormSq u ε x ^ (q - 1) *
        (∑ a, u a x * directionalDerivative Y (u a) x) ^ 2 := by
    simp_rw [show ∀ a, directionalDerivative Y (u a) x *
      (2 * q * regularizedCoefficientNormSq u ε x ^ (q - 1) *
        (∑ b, u b x * directionalDerivative Y (u b) x) * u a x) =
      (2 * q * regularizedCoefficientNormSq u ε x ^ (q - 1) *
        (∑ b, u b x * directionalDerivative Y (u b) x)) *
          (u a x * directionalDerivative Y (u a) x) from fun a => by ring]
    rw [← Finset.mul_sum]
    ring
  rw [h₁]
  have h₂ : (∑ a, directionalDerivative Y (u a) x *
      (regularizedCoefficientNormSq u ε x ^ q * directionalDerivative Y (u a) x)) =
      regularizedCoefficientNormSq u ε x ^ q * ∑ a, (directionalDerivative Y (u a) x) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [h₂, add_comm]

omit [FiniteDimensional ℝ E] in
/-- Nonnegative powers give coercive weighted scalar principal energy. -/
theorem weightedCoefficientDerivative_pairing_ge
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : σ → C^∞⟮I, M; ℝ⟯) (ε : ℝ) (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) (x : M) :
    (regularizedCoefficientNormSq u ε x) ^ q * ∑ a, (directionalDerivative Y (u a) x) ^ 2 ≤
      ∑ a, directionalDerivative Y (u a) x *
        directionalDerivative Y (regularizedCoefficientPower u ε hε q * u a) x := by
  rw [weightedCoefficientDerivative_pairing]
  apply le_add_of_nonneg_right
  have hp : 0 ≤ regularizedCoefficientNormSq u ε x := by
    rw [regularizedCoefficientNormSq_apply]
    positivity
  positivity

omit [FiniteDimensional ℝ E] in
/-- The scalar power used in Sobolev iteration has the exact weighted derivative bound. -/
theorem regularizedCoefficientPower_derivative_sq_le
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : σ → C^∞⟮I, M; ℝ⟯) (ε : ℝ) (hε : 0 < ε) (q : ℝ) (x : M) :
    (directionalDerivative Y (regularizedCoefficientPower u ε hε ((q + 1) / 2)) x) ^ 2 ≤
      (q + 1) ^ 2 * (regularizedCoefficientNormSq u ε x) ^ q *
        ∑ a, (directionalDerivative Y (u a) x) ^ 2 := by
  let r := regularizedCoefficientNormSq u ε x
  let a := ∑ i, (directionalDerivative Y (u i) x) ^ 2
  let b := ∑ i, u i x * directionalDerivative Y (u i) x
  have hr : 0 < r := by
    dsimp only [r]
    rw [regularizedCoefficientNormSq_apply]
    exact add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc : b ^ 2 ≤ r * a := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => u i x) (fun i => directionalDerivative Y (u i) x)
    have hnorm : (∑ i, (u i x) ^ 2) ≤ r := by
      dsimp only [r]
      rw [regularizedCoefficientNormSq_apply]
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right hnorm ha)
  have hpow : (r ^ ((q + 1) / 2 - 1)) ^ 2 = r ^ (q - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have hpow' : r ^ (q - 1) * r = r ^ q := by
    calc
      _ = r ^ (q - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ ((q - 1) + 1) := (Real.rpow_add hr _ _).symm
      _ = _ := by congr 1; ring
  rw [directionalDerivative_regularizedCoefficientPower]
  change (2 * ((q + 1) / 2) * r ^ ((q + 1) / 2 - 1) * b) ^ 2 ≤ (q + 1) ^ 2 * r ^ q * a
  rw [mul_pow, mul_pow, hpow]
  have h := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (sq_nonneg (q + 1)) (Real.rpow_nonneg hr.le (q - 1)))
  calc
    _ = (q + 1) ^ 2 * r ^ (q - 1) * b ^ 2 := by ring
    _ ≤ (q + 1) ^ 2 * r ^ (q - 1) * (r * a) := h
    _ = (q + 1) ^ 2 * (r ^ (q - 1) * r) * a := by ring
    _ = _ := by rw [hpow']

end DifferentialGeometry.Geometry.Hodge.Frame
