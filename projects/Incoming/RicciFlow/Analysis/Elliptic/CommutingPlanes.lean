/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # Commuting the sums of second derivatives on two coordinate planes

Only constant directions occur. Each interchange of adjacent derivatives
uses symmetry of the second derivative of a smooth scalar function.
-/

open scoped ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}

/-- Directional derivative along a constant vector in a real chart. -/
noncomputable def partialAlong (v : E) (f : E → ℝ) : E → ℝ :=
  fun x => fderiv ℝ f x v

/-- The sum of pure second derivatives along the two axes, with no
normalizing factor. On a complex coordinate disk it is four times the
diagonal Hermitian coefficient. -/
noncomputable def planeLaplacian (u v : E) (f : E → ℝ) : E → ℝ :=
  partialAlong u (partialAlong u f) + partialAlong v (partialAlong v f)

private theorem partial_smooth (u : E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialAlong u f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Exchange two real directions. -/
theorem partialAlong_commute (hf : ContDiff ℝ ∞ f) (u v : E) :
    partialAlong u (partialAlong v f) = partialAlong v (partialAlong u f) := by
  funext x
  have eq (a b : E) : partialAlong a (partialAlong b f) x =
      fderiv ℝ (fderiv ℝ f) x a b := by
    unfold partialAlong
    rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _)
      (differentiableAt_const b)]
    simp
  rw [eq, eq]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) u v

/-- Four adjacent exchanges reorder the two pairs. -/
theorem partialAlong_twice_commute (hf : ContDiff ℝ ∞ f) (u v : E) :
    partialAlong u (partialAlong u (partialAlong v (partialAlong v f))) =
    partialAlong v (partialAlong v (partialAlong u (partialAlong u f))) := by
  rw [partialAlong_commute (partial_smooth v hf) u v,
    partialAlong_commute (partial_smooth u (partial_smooth v hf)) u v,
    partialAlong_commute hf u v, partialAlong_commute (partial_smooth u hf) u v]

private theorem partial_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u : E) :
    partialAlong u (f + g) = partialAlong u f + partialAlong u g := by
  funext x
  simp only [partialAlong, Pi.add_apply]
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem partial_twice_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u : E) :
    partialAlong u (partialAlong u (f + g)) =
      partialAlong u (partialAlong u f) + partialAlong u (partialAlong u g) := by
  rw [partial_add hf hg, partial_add (partial_smooth u hf) (partial_smooth u hg)]

/-- Apply both plane operators to the same smooth potential. The two
planes may coincide. No orthogonality or choice of basis is used. -/
theorem planeLaplacian_commute (hf : ContDiff ℝ ∞ f) (u v a b : E) :
    planeLaplacian u v (planeLaplacian a b f) =
      planeLaplacian a b (planeLaplacian u v f) := by
  have h (z : E) := partial_smooth z (partial_smooth z hf)
  unfold planeLaplacian
  rw [partial_twice_add (h a) (h b), partial_twice_add (h a) (h b),
    partial_twice_add (h u) (h v), partial_twice_add (h u) (h v),
    partialAlong_twice_commute hf u a, partialAlong_twice_commute hf u b,
    partialAlong_twice_commute hf v a, partialAlong_twice_commute hf v b]
  exact add_add_add_comm _ _ _ _

/-- The real second derivatives of the two restrictions agree with the
two corresponding terms of the plane operator. -/
theorem planeLaplacian_zero (hf : ContDiff ℝ ∞ f) (u v : E) :
    planeLaplacian u v f 0 = deriv (deriv (fun t : ℝ => f (t • u))) 0 +
      deriv (deriv (fun t : ℝ => f (t • v))) 0 := by
  have line (w : E) (g : E → ℝ) (hg : ContDiff ℝ ∞ g) :
      deriv (fun t : ℝ => g (t • w)) = fun t : ℝ => partialAlong w g (t • w) := by
    funext t
    have hw : HasDerivAt (fun s : ℝ => s • w) w t := by
      simpa using (hasDerivAt_id' t).smul_const w
    exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hw).deriv
  rw [line u f hf, line v f hf, line u _ (partial_smooth u hf), line v _ (partial_smooth v hf)]
  simp [planeLaplacian]

end Real
