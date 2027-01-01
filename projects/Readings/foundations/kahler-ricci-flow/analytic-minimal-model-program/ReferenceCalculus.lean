/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Smooth tests for a metric on the resolution

The gradient is expressed in a real orthonormal frame, which need
not be continuous. Only its squared norm is used as a continuous
function. The trace identity uses a complex unitary frame.
-/

open Real Set
open scoped ContDiff RealInnerProductSpace

namespace MeasureTheory

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] {d : ℕ}

/-- Differential operators on smooth scalar functions for one metric.
The real Laplacian is divergence of gradient. -/
structure ReferenceCalculus (Z : Type*) (d : ℕ) where
  smooth : Set (Z → ℝ)
  grad : (Z → ℝ) → Z → EuclideanSpace ℝ (Fin (2 * d))
  lap : (Z → ℝ) → Z → ℝ

namespace ReferenceCalculus

variable {C : ReferenceCalculus Z d} {μ : Measure Z} {w : Z → ℝ} {q S : ℝ}

/-- Smooth calculus used on the prescribed solution w. The background
diagonal and the complex Hessian diagonal add up to one in a unitary
frame for the new metric. The Laplacian of 1 − w is minus twice the
trace of this Hessian. -/
structure IsReference (C : ReferenceCalculus Z d) (μ : Measure Z) (w : Z → ℝ) : Prop where
  normalized : ∀ x, w x ≤ 0
  continuous : Continuous w
  laplacian : Continuous (C.lap (fun y => 1 - w y))
  energy : Continuous (fun x => ‖C.grad (fun y => 1 - w y) x‖ ^ 2)
  trace : ∀ x, ∃ A H : Fin d → ℝ, (∀ i, 0 ≤ A i ∧ A i + H i = 1) ∧
    C.lap (fun y => 1 - w y) x = -2 * ∑ i, H i
  chain : ∀ F : ℝ → ℝ, ContDiffOn ℝ ∞ F (Ioi 0) →
    (fun x => F (1 - w x)) ∈ C.smooth ∧ ∀ x,
    C.grad (fun y => F (1 - w y)) x = deriv F (1 - w x) • C.grad (fun y => 1 - w y) x
  green : ∀ ψ ∈ C.smooth,
    (∫ x, ⟪C.grad ψ x, C.grad (fun y => 1 - w y) x⟫ ∂μ) =
      ∫ x, ψ x * (-C.lap (fun y => 1 - w y) x) ∂μ

/-- Sobolev inequality with unnormalized metric volume. -/
def Sobolev (C : ReferenceCalculus Z d) (μ : Measure Z) (q S : ℝ) : Prop :=
  ∀ ψ ∈ C.smooth, (∫ x, (ψ x ^ 2) ^ q ∂μ) ^ (1 / q) ≤
    S * ((∫ x, ‖C.grad ψ x‖ ^ 2 ∂μ) + ∫ x, ψ x ^ 2 ∂μ)

/-- Each diagonal Hessian coefficient is at most one. -/
theorem IsReference.lap_lower (ref : C.IsReference μ w) (x : Z) :
    -(2 * (d : ℝ)) ≤ C.lap (fun y => 1 - w y) x := by
  obtain ⟨A, H, h, eq⟩ := ref.trace x
  have he : ∑ i, H i ≤ ∑ _ : Fin d, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => (le_add_of_nonneg_left (h i).1).trans_eq (h i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at he
  rw [eq, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left he zero_le_two)

/-- Take ψ = F(1 − w) in both identities. One factor of the derivative
appears in Green's identity and two in the squared gradient. -/
theorem IsReference.scalar (ref : C.IsReference μ w) (sob : C.Sobolev μ q S) :
    HasScalarEnergy μ (fun y => 1 - w y) (C.lap (fun y => 1 - w y))
      (fun x => ‖C.grad (fun y => 1 - w y) x‖ ^ 2) q S := by
  refine ⟨continuous_const.sub ref.continuous, ref.laplacian, ref.energy, fun x => sq_nonneg _,
    fun x => (le_sub_self_iff 1).mpr (ref.normalized x), ?_, ?_⟩
  · intro F hf
    obtain ⟨sm, chain⟩ := ref.chain F hf
    simpa only [chain, real_inner_smul_left, real_inner_self_eq_norm_sq] using ref.green _ sm
  intro F hf
  obtain ⟨sm, chain⟩ := ref.chain F hf
  simpa only [chain, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using sob _ sm

end ReferenceCalculus

end MeasureTheory
