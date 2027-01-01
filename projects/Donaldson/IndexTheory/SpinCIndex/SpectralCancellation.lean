import IndexTheory.SpinCIndex.EigenspacePairing
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cancellation of convergent chiral spectral sums

The maps below are linear maps on inner product spaces, which need not be
complete. This permits a later application to smooth spinors with their actual
`L²` inner product; it does not assert that a Dirac operator is bounded on `L²`.

Formal pairing identifies the zero eigenspaces with the actual chiral kernels.
The explicit nonzero-eigenspace equivalence cancels every other term. Absolute
convergence of one weighted sum implies that of the other, since their terms
agree away from zero. Both convergence proofs are used before subtracting `tsum`s.

These are identities of sums of `Module.finrank`. To interpret them as heat
traces requires finite-dimensional eigenspaces, spectral completeness, smooth
regularity and the trace comparison for the genuine heat realization. Those
geometric/spectral producers, and the Fredholm cokernel comparison, remain
separate inputs to the eventual index theorem.
-/

noncomputable section

open Module.End
open scoped InnerProductSpace BigOperators

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A formal adjoint pairing identifies the kernel of the squared operator
with the kernel of the first operator, without completeness or boundedness. -/
theorem ker_comp_eq_of_formal_pairing (f : E →ₗ[𝕜] F) (g : F →ₗ[𝕜] E)
    (hpair : ∀ x y, ⟪f x, y⟫_𝕜 = ⟪x, g y⟫_𝕜) :
    (g.comp f).ker = f.ker := by
  ext x
  constructor
  · intro hx
    change f x = 0
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    rw [hpair]
    change g (f x) = 0 at hx
    rw [hx, inner_zero_right]
  · intro hx
    change g (f x) = 0
    change f x = 0 at hx
    rw [hx, map_zero]

/-- The opposite squared operator has the opposite chiral kernel. -/
theorem ker_comp_swap_eq_of_formal_pairing (f : E →ₗ[𝕜] F) (g : F →ₗ[𝕜] E)
    (hpair : ∀ x y, ⟪f x, y⟫_𝕜 = ⟪x, g y⟫_𝕜) :
    (f.comp g).ker = g.ker := by
  apply ker_comp_eq_of_formal_pairing g f
  intro y x
  rw [← inner_conj_symm (g y) x, ← hpair, inner_conj_symm]

end LinearMap

namespace IndexTheory.SpinCIndex

section Modules

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The two chiral multiplicity sums converge together: their terms agree
away from the single zero eigenvalue. No formal pairing is needed here. -/
theorem summable_weighted_eigenspace_finrank_iff
    (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V) (w : ℝ → ℝ) :
    Summable (fun r : ℝ =>
      w r * (Module.finrank ℂ (eigenspace (g.comp f) (r : ℂ)) : ℝ)) ↔
    Summable (fun r : ℝ =>
      w r * (Module.finrank ℂ (eigenspace (f.comp g) (r : ℂ)) : ℝ)) := by
  apply summable_congr_cofinite
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℝ)] with r hr
  rw [LinearMap.finrank_eigenspace_comp_eq f g (r : ℂ)
    (Complex.ofReal_ne_zero.mpr hr)]

end Modules

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Subtracting two absolutely convergent sums of weighted eigenspace finite
ranks leaves precisely the zero-mode contribution. The weights are arbitrary;
the pairing of the nonzero eigenspaces is derived from the actual two maps. -/
theorem tsum_weighted_eigenspace_finrank_sub
    (f : E →ₗ[ℂ] F) (g : F →ₗ[ℂ] E)
    (hpair : ∀ x y, ⟪f x, y⟫_ℂ = ⟪x, g y⟫_ℂ)
    (w : ℝ → ℝ)
    (hplus : Summable (fun r : ℝ =>
      w r * (Module.finrank ℂ (eigenspace (g.comp f) (r : ℂ)) : ℝ))) :
    (∑' r : ℝ, w r * (Module.finrank ℂ (eigenspace (g.comp f) (r : ℂ)) : ℝ)) -
        (∑' r : ℝ, w r * (Module.finrank ℂ (eigenspace (f.comp g) (r : ℂ)) : ℝ)) =
      w 0 * ((Module.finrank ℂ f.ker : ℝ) - (Module.finrank ℂ g.ker : ℝ)) := by
  have hminus := (summable_weighted_eigenspace_finrank_iff f g w).mp hplus
  rw [← hplus.tsum_sub hminus]
  calc
    _ = w 0 * (Module.finrank ℂ (eigenspace (g.comp f) (0 : ℂ)) : ℝ) -
        w 0 * (Module.finrank ℂ (eigenspace (f.comp g) (0 : ℂ)) : ℝ) := by
      apply tsum_eq_single (0 : ℝ)
      intro r hr
      rw [LinearMap.finrank_eigenspace_comp_eq f g (r : ℂ)
        (Complex.ofReal_ne_zero.mpr hr), sub_self]
    _ = _ := by
      rw [eigenspace_zero, eigenspace_zero,
        LinearMap.ker_comp_eq_of_formal_pairing f g hpair,
        LinearMap.ker_comp_swap_eq_of_formal_pairing f g hpair, mul_sub]

/-- The convergent exponential-weighted spectral sums have constant
difference equal to the chiral kernel finite-rank difference. Positive time
is sufficient in the future heat application once summability is proved;
this identity itself holds at every time where both displayed sums converge. -/
theorem tsum_exp_eigenspace_finrank_sub_eq_kernel_difference
    (f : E →ₗ[ℂ] F) (g : F →ₗ[ℂ] E)
    (hpair : ∀ x y, ⟪f x, y⟫_ℂ = ⟪x, g y⟫_ℂ) (t : ℝ)
    (hplus : Summable (fun r : ℝ =>
      Real.exp (-t * r) * (Module.finrank ℂ (eigenspace (g.comp f) (r : ℂ)) : ℝ))) :
    (∑' r : ℝ, Real.exp (-t * r) *
        (Module.finrank ℂ (eigenspace (g.comp f) (r : ℂ)) : ℝ)) -
      (∑' r : ℝ, Real.exp (-t * r) *
        (Module.finrank ℂ (eigenspace (f.comp g) (r : ℂ)) : ℝ)) =
      (Module.finrank ℂ f.ker : ℝ) - (Module.finrank ℂ g.ker : ℝ) := by
  simpa only [mul_zero, Real.exp_zero, one_mul] using
    tsum_weighted_eigenspace_finrank_sub f g hpair
      (fun r => Real.exp (-t * r)) hplus

end IndexTheory.SpinCIndex
