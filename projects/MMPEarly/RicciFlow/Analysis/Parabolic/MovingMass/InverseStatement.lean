/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.NativeH10Multiplier

/-! SOURCE only: complete statements and unelaborated proof candidates. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- Exact inverse intertwining is forced by the same actual forward realization. -/
theorem inverse_intertwining
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ι : V →L[ℝ] W) (A : W ≃L[ℝ] W) (A₁ : V ≃L[ℝ] V)
    (h : ∀ v, ι (A₁ v) = A (ι v)) (v : V) :
    ι (A₁.symm v) = A.symm (ι v) := by
  apply A.injective
  simpa only [A.apply_symm_apply, A₁.apply_symm_apply] using (h (A₁.symm v)).symm
/-- No new quotient or completion is introduced by inverse construction. -/
theorem inverse_law {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W ≃L[ℝ] W) (f : W) : A.symm (A f) = f ∧ A (A.symm f) = f :=
  ⟨A.symm_apply_apply f, A.apply_symm_apply f⟩

end Pro.MovingMass
