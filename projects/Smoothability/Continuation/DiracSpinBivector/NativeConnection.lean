import Continuation.DiracSpinBivector.NativeDifferential
import Continuation.DiracSupertraceAlgebra.MatrixTrace
import Smoothability.Topology.TangentSpinConnectionLocal

/-! The original local spin connection has the exact bivector coefficient and zero supertrace. -/
noncomputable section
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
namespace Smoothability.TangentSpinLift.SmoothFrameLiftCover
open PositiveCliffordQuaternionic
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Every original local spin coefficient is the exact quarter-weighted bivector sum
of the original metric frame connection matrix, on its actual chart domain. -/
theorem toMatrix_spinConnectionLocal (a x : M) (hx : x ∈ c.cover a)
    (v : TangentSpace I x) :
    LinearMap.toMatrix' (c.spinConnectionLocal a x hx v).toLinearMap =
      (1 / 4 : ℂ) • (∑ i : Fin 4, ∑ j : Fin 4,
        (c.frameConnectionMatrix a x v i j : ℂ) •
          (symbol (Pi.single i 1) * symbol (Pi.single j 1))) :=
  toMatrix_spinLinearRepresentationDifferential (c.frameConnectionSkew a x hx v)

private theorem weighted_trace_eq (D : S →ₗ[ℂ] S) :
    LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp D) =
      Matrix.trace (chirality * LinearMap.toMatrix' D) := by
  rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']

/-- The original local spin connection coefficient has zero chirality-weighted trace. -/
theorem trace_chirality_spinConnectionLocal (a x : M) (hx : x ∈ c.cover a)
    (v : TangentSpace I x) :
    LinearMap.trace ℂ S
      ((Matrix.toLin' chirality).comp (c.spinConnectionLocal a x hx v).toLinearMap) = 0 := by
  rw [weighted_trace_eq, c.toMatrix_spinConnectionLocal a x hx v]
  simp only [mul_smul_comm, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
    ← mul_assoc, trace_chirality_symbol_mul, smul_zero, Finset.sum_const_zero]

end Smoothability.TangentSpinLift.SmoothFrameLiftCover
