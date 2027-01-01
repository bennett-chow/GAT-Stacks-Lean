import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TotalNabla0S
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ContractionLeibniz

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual total covariant derivative obeys the tensor product rule. -/
theorem totalNabla0SFun_product_apply {s q : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) s)
    (B : Tensor0SField (I := I) (M := M) (n := ∞) q)
    (x : M) (X : TangentSpace I x) (v : Fin (s + q) → TangentSpace I x) :
    totalNabla0SFun (s + q) cov (tensor0SFieldProduct ∞ A B) x (Fin.cons X v) =
      totalNabla0SFun s cov A x (Fin.cons X (v ∘ Fin.castAdd q)) *
        B x (v ∘ Fin.natAdd s) +
      A x (v ∘ Fin.castAdd q) *
        totalNabla0SFun q cov B x (Fin.cons X (v ∘ Fin.natAdd s)) := by
  classical
  obtain ⟨Xsec, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  choose V hV using fun i => ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v i)
  let hA := totalNabla0S_regularity s cov hcov A
  let hB := totalNabla0S_regularity q cov hcov B
  have h := nabla0SFun_product_eval cov A B
    (totalNabla0S s cov A hA) (totalNabla0S q cov B hB)
    (totalNabla0S_realizes s cov A hA) (totalNabla0S_realizes q cov B hB) Xsec V x
  rw [← totalNabla0SFun_apply_section] at h
  simp only [totalNabla0S_apply, hX, hV] at h
  exact h

end DifferentialGeometry.Tensor0SBundle
