import IndexTheory.SpinCIndex.HilbertDiagonal
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral multipliers on all original eigenvectors

The bounded diagonal construction acts by the same multiplier on every
eigenvector of the original symmetric operator, not only its chosen basis.
Consequently it is independent of choices of eigenbases and of the supplied
uniform bound. This is the operator comparison required for heat evolution of
the original smooth Dirac eigenvectors.
-/

noncomputable section

open Module.End
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Coordinates of an eigenvector vanish outside its actual eigenvalue block. -/
theorem repr_eq_zero_of_eigenvalue_ne (b : HilbertBasis ι 𝕜 H)
    (T : H →L[𝕜] H) (hT : T.toLinearMap.IsSymmetric) (μ : ι → 𝕜)
    (hb : ∀ i, T (b i) = μ i • b i) {ν : 𝕜} {x : H}
    (hx : T x = ν • x) (i : ι) (hne : μ i ≠ ν) : b.repr x i = 0 := by
  have hv : HasEigenvector T.toLinearMap (μ i) (b i) :=
    ⟨mem_eigenspace_iff.mpr (hb i), norm_ne_zero_iff.mp
      (by rw [b.orthonormal.norm_eq_one]; exact one_ne_zero)⟩
  have hreal := hT.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector hv)
  have he := hT (b i) x
  change inner 𝕜 (T (b i)) x = inner 𝕜 (b i) (T x) at he
  rw [hb, hx, inner_smul_left, inner_smul_right, hreal] at he
  simpa only [b.repr_apply_apply] using (mul_eq_mul_right_iff.mp he).resolve_left hne

/-- A bounded spectral multiplier acts on every eigenvector of the original
operator by its eigenvalue, with no finite-dimensionality assumption. -/
theorem boundedDiagonal_apply_of_eigenvector (b : HilbertBasis ι 𝕜 H)
    (T : H →L[𝕜] H) (hT : T.toLinearMap.IsSymmetric) (μ : ι → 𝕜)
    (hb : ∀ i, T (b i) = μ i • b i) (w : 𝕜 → 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ i, ‖w (μ i)‖ ≤ C)
    {ν : 𝕜} {x : H} (hx : T x = ν • x) :
    b.boundedDiagonal (fun i => w (μ i)) hC hw x = w ν • x := by
  apply b.repr.injective
  ext i
  simp only [boundedDiagonal_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : μ i = ν
  · rw [hi]
  · rw [b.repr_eq_zero_of_eigenvalue_ne T hT μ hb hx i hi, mul_zero, mul_zero]

/-- The bounded functional calculus obtained from complete eigenbases is
independent of the basis and the proof or value of its uniform bound. -/
theorem boundedDiagonal_eq_of_eigenbases (b : HilbertBasis ι 𝕜 H)
    (e : HilbertBasis κ 𝕜 H) (T : H →L[𝕜] H) (hT : T.toLinearMap.IsSymmetric)
    (μ : ι → 𝕜) (ν : κ → 𝕜) (hb : ∀ i, T (b i) = μ i • b i)
    (he : ∀ j, T (e j) = ν j • e j) (w : 𝕜 → 𝕜)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hw : ∀ i, ‖w (μ i)‖ ≤ C) (hv : ∀ j, ‖w (ν j)‖ ≤ B) :
    b.boundedDiagonal (fun i => w (μ i)) hC hw =
      e.boundedDiagonal (fun j => w (ν j)) hB hv := by
  apply b.continuousLinearMap_ext
  intro i
  rw [boundedDiagonal_apply_basis,
    e.boundedDiagonal_apply_of_eigenvector T hT ν he w hB hv (hb i)]

end HilbertBasis
