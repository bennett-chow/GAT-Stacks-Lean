import Mathlib.LinearAlgebra.Trace

/-! Trace conjugacy with an intertwined weighting endomorphism. -/
namespace LinearMap
variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Weighted traces are unchanged by an equivalence that intertwines the weighting maps. -/
theorem trace_comp_conj_of_intertwining (e : M ≃ₗ[R] N)
    (ΓM : M →ₗ[R] M) (ΓN : N →ₗ[R] N)
    (hΓ : ∀ u, e (ΓM u) = ΓN (e u)) (T : M →ₗ[R] M) :
    trace R N (ΓN.comp (e.conj T)) = trace R M (ΓM.comp T) := by
  have heq : ΓN.comp (e.conj T) = e.conj (ΓM.comp T) := by
    ext u
    exact (hΓ (T (e.symm u))).symm
  rw [heq, trace_conj']

end LinearMap
