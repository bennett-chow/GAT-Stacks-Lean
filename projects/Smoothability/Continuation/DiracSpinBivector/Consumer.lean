import Continuation.DiracSpinBivector.All

/-! Consumers retain the actual Spin differential and original local connection coefficient. -/
noncomputable section
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
namespace Smoothability.PositiveCliffordQuaternionic
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing

example (A : LieAlgebra.Orthogonal.so (Fin 4) ℝ) (ψ : Fin 4 → ℂ) :
    spinLinearRepresentationDifferential (spinConnectionTangentLift A) ψ =
      (1 / 4 : ℂ) • ((∑ i : Fin 4, ∑ j : Fin 4,
        ((A : Matrix (Fin 4) (Fin 4) ℝ) i j : ℂ) •
          (symbol (Pi.single i 1) * symbol (Pi.single j 1))) *ᵥ ψ) := by
  have h := congrArg (fun T : Matrix (Fin 4) (Fin 4) ℂ => T *ᵥ ψ)
    (toMatrix_spinLinearRepresentationDifferential A)
  simpa only [LinearMap.toMatrix'_mulVec, Matrix.smul_mulVec] using! h

example : ∃ A : LieAlgebra.Orthogonal.so (Fin 4) ℝ,
    (spinLinearRepresentationDifferential (spinConnectionTangentLift A)).toLinearMap ≠ 0 := by
  let R : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  have hR : R ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ := by
    apply (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ R).mpr
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [R]
  let A : LieAlgebra.Orthogonal.so (Fin 4) ℝ := ⟨R, hR⟩
  have hval : LinearMap.toMatrix'
      (spinLinearRepresentationDifferential (spinConnectionTangentLift A)).toLinearMap 0 0 =
      Complex.I / 2 := by
    rw [toMatrix_spinLinearRepresentationDifferential]
    norm_num [A, R, symbol, Fin.sum_univ_succ, Pi.single_apply]
    ring
  refine ⟨A, ?_⟩
  intro hzero
  rw [hzero, map_zero] at hval
  exact (div_ne_zero Complex.I_ne_zero (by norm_num)) hval.symm

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M) (c : s.SmoothFrameLiftCover)

example (a x : M) (hx : x ∈ c.cover a) (v : TangentSpace I x) :
    LinearMap.toMatrix' (c.spinConnectionLocal a x hx v).toLinearMap =
      (1 / 4 : ℂ) • (∑ i : Fin 4, ∑ j : Fin 4,
        (c.frameConnectionMatrix a x v i j : ℂ) •
          (symbol (Pi.single i 1) * symbol (Pi.single j 1))) ∧
    LinearMap.trace ℂ (Fin 4 → ℂ)
      ((Matrix.toLin' chirality).comp (c.spinConnectionLocal a x hx v).toLinearMap) = 0 :=
  ⟨c.toMatrix_spinConnectionLocal a x hx v, c.trace_chirality_spinConnectionLocal a x hx v⟩

end Smoothability.PositiveCliffordQuaternionic
