/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.Lyapunov
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # Smooth positive square roots of real matrices

At a positive definite matrix, the canonical `CFC.sqrt` is smooth within the cone
of positive semidefinite matrices. Consequently it is smooth along any smooth
matrix family that stays in that cone near the point in question.

The restriction to this cone matters: `CFC.sqrt` is totalized outside its functional
calculus domain. We use the inverse function theorem for squaring on all matrices,
then identify its smooth local inverse with `CFC.sqrt` on the cone by continuity.
The invertible derivative is the Lyapunov operator.

All analytic statements use the Euclidean operator norm on matrices.
-/

open scoped Matrix.Norms.L2Operator MatrixOrder Topology ContDiff
open Filter

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The canonical positive square root is smooth within the positive semidefinite
cone at every positive definite real matrix. -/
theorem PosDef.contDiffWithinAt_sqrt {A : Matrix n n ℝ} (hA : A.PosDef) :
    ContDiffWithinAt ℝ ∞ CFC.sqrt {B : Matrix n n ℝ | B.PosSemidef} A := by
  let P := CFC.sqrt A
  have hP : P.PosDef := isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt A hA.isStrictlyPositive)
  let e : Matrix n n ℝ ≃L[ℝ] Matrix n n ℝ :=
    (LinearEquiv.ofBijective (lyapunov P) hP.lyapunov_bijective).toContinuousLinearEquiv
  let f : Matrix n n ℝ → Matrix n n ℝ := fun X => X * X
  have hf : ContDiffAt ℝ ∞ f P := (contDiff_id.mul contDiff_id).contDiffAt
  have hf' : HasFDerivAt f (e : Matrix n n ℝ →L[ℝ] Matrix n n ℝ) P := by
    have he : (e : Matrix n n ℝ →L[ℝ] Matrix n n ℝ) =
        id P • ContinuousLinearMap.id ℝ (Matrix n n ℝ) +
          MulOpposite.op (id P) • ContinuousLinearMap.id ℝ (Matrix n n ℝ) := by
      ext X i j
      rfl
    rw [he]
    exact (hasFDerivAt_id (𝕜 := ℝ) P).fun_mul' (hasFDerivAt_id (𝕜 := ℝ) P)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hsq : f P = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hcont : ContinuousWithinAt CFC.sqrt {B : Matrix n n ℝ | B.PosSemidef} A := by
    simpa only [nonneg_iff_posSemidef] using
      (CFC.continuousOn_sqrt (A := Matrix n n ℝ)) A hA.posSemidef.nonneg
  have hinv := hf.to_localInverse hf' hn
  rw [hsq] at hinv
  apply hinv.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hA.posSemidef
  have hleft := (hf.hasStrictFDerivAt' hf' hn).eventually_left_inverse
  have hevent := hcont.eventually hleft
  filter_upwards [hevent, self_mem_nhdsWithin] with B hB hpos
  change hf.localInverse hf' hn (CFC.sqrt B * CFC.sqrt B) = CFC.sqrt B at hB
  rw [CFC.sqrt_mul_sqrt_self B hpos.nonneg] at hB
  exact hB.symm

/-- The canonical positive square root is smooth on the positive definite cone. -/
theorem contDiffOn_sqrt_posDef :
    ContDiffOn ℝ ∞ CFC.sqrt {A : Matrix n n ℝ | A.PosDef} :=
  fun _ hA => hA.contDiffWithinAt_sqrt.mono fun _ hB => hB.posSemidef

end Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth positive semidefinite matrix family has a smooth canonical square
root wherever its value is positive definite. Positivity is needed only locally. -/
theorem ContDiffWithinAt.matrix_sqrt {f : E → Matrix n n ℝ} {s : Set E} {x : E}
    (hf : ContDiffWithinAt ℝ ∞ f s x) (hpos : (f x).PosDef)
    (hnear : ∀ᶠ y in 𝓝[s] x, (f y).PosSemidef) :
    ContDiffWithinAt ℝ ∞ (fun y => CFC.sqrt (f y)) s x :=
  hpos.contDiffWithinAt_sqrt.comp_of_preimage_mem_nhdsWithin x hf hnear

/-- Smoothness of the positive square root along a matrix family that is locally
positive semidefinite and positive definite at the point. -/
theorem ContDiffAt.matrix_sqrt {f : E → Matrix n n ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hpos : (f x).PosDef)
    (hnear : ∀ᶠ y in 𝓝 x, (f y).PosSemidef) :
    ContDiffAt ℝ ∞ (fun y => CFC.sqrt (f y)) x :=
  ContDiffWithinAt.matrix_sqrt hf hpos (by simpa only [nhdsWithin_univ] using hnear)
