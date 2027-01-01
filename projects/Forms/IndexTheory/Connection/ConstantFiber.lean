import DifferentialGeometry.Geometry.Connection.Connector
import DifferentialGeometry.Bundle.Point

/-! # A connection differentiates within a fixed vector fiber -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace CovariantDerivative
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]

/-- A connection differentiates a map into a fixed vector fiber by its ordinary derivative. -/
theorem connector_mfderiv_const_base
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [TopologicalSpace P] [ChartedSpace HP P]
    (cov : CovariantDerivative I F V)
    {x : M} {Z : P → V x} {p : P}
    (hZ : ContMDiffAt IP 𝓘(ℝ, V x) 1 Z p) (U : TangentSpace IP p) :
    cov.connector (⟨x, Z p⟩ : TotalSpace F V)
      (mfderiv IP (I.prod 𝓘(ℝ,F)) (fun q => (⟨x, Z q⟩ : TotalSpace F V)) p U) =
      mvfderiv IP Z p U := by
  let e := trivializationAt F V x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have hz := (DifferentialGeometry.contMDiff_fiberInclusion (IB := I) (F := F)
    (V := V) x).contMDiffAt.comp p hZ
  rw [cov.connector_mfderiv_eq e he (hz.mdifferentiableAt (by simp)), mfderiv_const,
    zero_apply, map_zero, zero_apply, add_zero]
  have hd := congrArg (fun L => L U)
    ((mdifferentiableAt_const (c := e.continuousLinearMapAt ℝ x)).mvfderiv_clm_apply
      (hZ.mdifferentiableAt (by simp)))
  simp only [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero,
    ContinuousLinearMap.comp_apply] at hd
  rw [hd, e.symmL_continuousLinearMapAt he]

end CovariantDerivative
