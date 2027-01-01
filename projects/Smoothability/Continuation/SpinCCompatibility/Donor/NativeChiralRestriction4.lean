import Continuation.SpinCCompatibility.Donor.NativeDirac4

/-! # Exact donor chiral restriction lemmas for the native connection -/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix

/-- Every infinitesimal spin-c connection coefficient preserves chirality. -/
theorem spinCMatrix_chirality (u : SpinCCoefficients) :
    chirality * spinCMatrix u = spinCMatrix u * chirality := by
  simp [spinCMatrix, spinLift, mul_add, add_mul,
    chirality_commutes_twoFormClifford]

namespace BundleSquareTransport4.Helpers

private theorem matrix_mem_chirality_eigenspace (B : SpinMatrix)
    (hB : chirality * B = B * chirality) (eigenvalue : ℂ) {ψ : SpinorFiber}
    (hψ : ψ ∈ fiberChirality.eigenspace eigenvalue) :
    B.toEuclideanLin ψ ∈ fiberChirality.eigenspace eigenvalue := by
  rw [Module.End.mem_eigenspace_iff] at hψ ⊢
  have h := congrArg (fun D : SpinMatrix => D.toEuclideanLin ψ) hB
  simp only [Matrix.toLpLin_mul_same] at h
  change fiberChirality (B.toEuclideanLin ψ) = B.toEuclideanLin (fiberChirality ψ) at h
  rw [h, hψ, map_smul]

theorem chiralSymbolPlus_coe (v : EuclideanSpace ℝ (Fin 4)) (ψ : positiveSpinors) :
    (chiralSymbolPlus v ψ : SpinorFiber) = fiberSymbol v (ψ : SpinorFiber) := rfl

theorem chiralSymbolMinus_coe (v : EuclideanSpace ℝ (Fin 4)) (ψ : negativeSpinors) :
    (chiralSymbolMinus v ψ : SpinorFiber) = fiberSymbol v (ψ : SpinorFiber) := rfl

theorem fiberSymbol_axis (a : Fin 4) (ψ : SpinorFiber) :
    fiberSymbol (EuclideanSpace.single a 1) ψ = matrixAction (clifford a) ψ := by
  rw [fiberSymbol_eq, ← representation_symbol, representation_basis, matrixAction_apply]

section Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

theorem positiveForm_coe (A : SpinCConnectionForms4 C) (i : ι) (x : M)
    (X : TangentSpace I x) (ψ : positiveSpinors) :
    (A.positiveForm i x X ψ : SpinorFiber) =
      (A.matrixForm i x X).toEuclideanLin (ψ : SpinorFiber) := by
  have hB : chirality * A.matrixForm i x X = A.matrixForm i x X * chirality :=
    spinCMatrix_chirality _
  let z : positiveSpinors := ⟨(A.matrixForm i x X).toEuclideanLin ψ,
    matrix_mem_chirality_eigenspace _ hB 1 ψ.property⟩
  exact congrArg Subtype.val (positiveSpinorEquiv.apply_symm_apply z)

theorem negativeForm_coe (A : SpinCConnectionForms4 C) (i : ι) (x : M)
    (X : TangentSpace I x) (ψ : negativeSpinors) :
    (A.negativeForm i x X ψ : SpinorFiber) =
      (A.matrixForm i x X).toEuclideanLin (ψ : SpinorFiber) := by
  have hB : chirality * A.matrixForm i x X = A.matrixForm i x X * chirality :=
    spinCMatrix_chirality _
  let z : negativeSpinors := ⟨(A.matrixForm i x X).toEuclideanLin ψ,
    matrix_mem_chirality_eigenspace _ hB (-1) ψ.property⟩
  exact congrArg Subtype.val (negativeSpinorEquiv.apply_symm_apply z)

end Connection

end BundleSquareTransport4.Helpers
end
end IndexTheory.Index.Spin4
