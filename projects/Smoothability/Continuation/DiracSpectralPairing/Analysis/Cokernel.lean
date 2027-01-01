import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Module.LinearMap.Index

/-! The genuine opposite-kernel and actual cokernel comparison.
The map from the opposite kernel is exactly the original inclusion j.
The quotient is the actual target modulo the actual range, not its closure.
Adapted from the already accepted full-Dirac construction in
Smoothability/Topology/TangentSpinorDiracFredholm.lean:28–63.
-/
noncomputable section
namespace Smoothability.DiracSpectralPairing

variable {𝕜 V W H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
  (i : V →L[𝕜] H) (j : W →L[𝕜] K)
  (D : V →L[𝕜] K) (E : W →L[𝕜] H)
  (hdom : ∀ x y, (∀ v, inner 𝕜 (D v) x = inner 𝕜 (i v) y) ↔
    ∃ w, j w = x ∧ E w = y)

/-- The actual opposite inclusion sends the opposite kernel to range(D) orthogonal. -/
def oppositeKernelToRangeOrthogonal : E.ker →ₗ[𝕜] D.rangeᗮ :=
  (j.toLinearMap.comp E.ker.subtype).codRestrict D.rangeᗮ (by
    intro w y hy
    obtain ⟨v, rfl⟩ := hy
    change inner 𝕜 (D v) (j (w : W)) = 0
    have hw := ((hdom (j (w : W)) (0 : H)).mpr ⟨w, rfl, w.property⟩) v
    simpa only [inner_zero_right] using hw)

variable (hj : Function.Injective j)

/-- Maximal weak-domain identification gives every actual range-orthogonal vector. -/
def oppositeKernelEquivRangeOrthogonal : E.ker ≃ₗ[𝕜] D.rangeᗮ :=
  LinearEquiv.ofBijective (oppositeKernelToRangeOrthogonal i j D E hdom) (by
    constructor
    · intro u v huv
      apply Subtype.ext
      exact hj (congrArg Subtype.val huv)
    · intro x
      have hx : ∀ v, inner 𝕜 (D v) (x : K) = inner 𝕜 (i v) (0 : H) := by
        intro v
        simpa only [inner_zero_right] using x.property (D v) ⟨v, rfl⟩
      obtain ⟨w, hjw, hEw⟩ := (hdom (x : K) (0 : H)).mp hx
      exact ⟨⟨w, hEw⟩, Subtype.ext hjw⟩)

/-- The map retains the original inclusion value, with no rescaling or conjugation. -/
theorem oppositeKernelEquivRangeOrthogonal_apply (w : E.ker) :
    (oppositeKernelEquivRangeOrthogonal i j D E hdom hj w : K) = j (w : W) := rfl

variable [CompleteSpace K]
  (hclosed : IsClosed (D.range : Set K))

/-- The original algebraic cokernel is isomorphic to the actual opposite kernel. -/
def cokernelEquivOppositeKernel : (K ⧸ D.range) ≃ₗ[𝕜] E.ker := by
  let _ : CompleteSpace D.range := hclosed.completeSpace_coe
  exact D.range.quotientEquivOrthogonal.toLinearEquiv.trans
    (oppositeKernelEquivRangeOrthogonal i j D E hdom hj).symm

/-- The inverse sends an opposite zero mode to the quotient class of its original inclusion. -/
theorem cokernelEquivOppositeKernel_symm_apply (w : E.ker) :
    (cokernelEquivOppositeKernel i j D E hdom hj hclosed).symm w =
      Submodule.Quotient.mk (j (w : W)) := by
  let _ : CompleteSpace D.range := hclosed.completeSpace_coe
  change D.range.quotientEquivOrthogonal.symm
    (oppositeKernelEquivRangeOrthogonal i j D E hdom hj w) = _
  exact D.range.quotientEquivOrthogonal_symm_eq_mk _ _

include i j hdom hj hclosed in
/-- Equality of the two genuine defect-space dimensions. -/
theorem finrank_cokernel_eq_opposite_kernel :
    Module.finrank 𝕜 (K ⧸ D.range) = Module.finrank 𝕜 E.ker :=
  (cokernelEquivOppositeKernel i j D E hdom hj hclosed).finrank_eq

include i j hdom hj hclosed in
/-- Finite dimensionality transfers from the actual opposite kernel. -/
theorem finiteDimensional_cokernel [FiniteDimensional 𝕜 E.ker] :
    FiniteDimensional 𝕜 (K ⧸ D.range) :=
  (cokernelEquivOppositeKernel i j D E hdom hj hclosed).symm.finiteDimensional

include i j hdom hj hclosed in
/-- The existing algebraic index has the kernel-minus-opposite-kernel formula.
Its interpretation as a finite Fredholm index additionally uses the existing
finite-dimensional kernel evidence, not the convention for infinite finrank. -/
theorem index_eq_kernel_sub_opposite_kernel :
    D.toLinearMap.index = (Module.finrank 𝕜 D.ker : ℤ) - Module.finrank 𝕜 E.ker := by
  rw [LinearMap.index_eq_finrank_sub,
    finrank_cokernel_eq_opposite_kernel i j D E hdom hj hclosed]

end Smoothability.DiracSpectralPairing
