import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

/-! # Traces on a finite subspace spanned by selected Hilbert-basis vectors -/
noncomputable section
open scoped InnerProductSpace

namespace HilbertBasis
variable {𝕜 V ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Fintype κ]

/-- An orthonormal selection with the dimension of a finite subspace computes
its endomorphism trace using the original ambient inner product. -/
theorem sum_inner_eq_trace_on_subspace
    (b : HilbertBasis ι 𝕜 V) (S : Submodule 𝕜 V) [FiniteDimensional 𝕜 S]
    (i : κ → ι) (hi : Function.Injective i)
    (hm : ∀ k, b (i k) ∈ S) (hc : Fintype.card κ = Module.finrank 𝕜 S)
    (A : S →ₗ[𝕜] S) :
    (∑ k, ⟪b (i k), (A ⟨b (i k), hm k⟩ : V)⟫_𝕜) = LinearMap.trace 𝕜 S A := by
  classical
  let v : κ → S := fun k => ⟨b (i k), hm k⟩
  have hv : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    intro j k
    change ⟪b (i j), b (i k)⟫_𝕜 = _
    rw [(orthonormal_iff_ite.mp b.orthonormal) (i j) (i k)]
    simp only [hi.eq_iff]
  let B := OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank' hc).ge
  have hB : ∀ k, B k = v k := fun k =>
    congrFun (OrthonormalBasis.coe_mk hv _) k
  rw [LinearMap.trace_eq_sum_inner A B]
  apply Finset.sum_congr rfl
  intro k _
  rw [hB]
  rfl

end HilbertBasis
