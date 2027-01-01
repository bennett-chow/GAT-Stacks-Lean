/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.CompactCoefficientBounds
import Mathlib.Analysis.Normed.Operator.Extend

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
/-- Exact core action on the existing rank-(0,1) tensors. Smoothness/support preservation
are outputs; the coefficient is the explicit physical one above. -/
def CovectorCoreContract : Prop :=
  ∀ h g : SmoothRiemannianMetric I M,
    ∃ B : SmoothCcTensor h 0 1 ≃ₗ[ℝ] SmoothCcTensor h 0 1,
      (∀ u x, nativeCoreCovector h (B u) x = covCoefficient h g x (nativeCoreCovector h u x)) ∧
      (∀ u x, nativeCoreCovector h (B.symm u) x = covCoefficient g h x (nativeCoreCovector h u x)) ∧
      (∀ u, closure {x | (B u).toSection x ≠ 0} = closure {x | u.toSection x ≠ 0})
/-- Literal core action of an operator on the original localized L² subspace. -/
def L2Action (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1) : Prop :=
  ∀ u : SmoothCcTensor h 0 1, closure {x | u.toSection x ≠ 0} ⊆ Ω →
    ∀ f : nativeDomainL2 h Ω 0 1, f.val = (u : TensorL2 0 1 h) →
      ∃ v : SmoothCcTensor h 0 1,
        closure {x | v.toSection x ≠ 0} ⊆ Ω ∧
        (∀ x, nativeCoreCovector h v x = covCoefficient h g x (nativeCoreCovector h u x)) ∧
        (A f).val = (v : TensorL2 0 1 h)
/-- Inverse retains the fixed reference Hilbert space h. -/
def L2InverseAction (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1) : Prop :=
  ∀ u : SmoothCcTensor h 0 1, closure {x | u.toSection x ≠ 0} ⊆ Ω →
    ∀ f : nativeDomainL2 h Ω 0 1, f.val = (u : TensorL2 0 1 h) →
      ∃ v : SmoothCcTensor h 0 1,
        closure {x | v.toSection x ≠ 0} ⊆ Ω ∧
        (∀ x, nativeCoreCovector h v x = covCoefficient g h x (nativeCoreCovector h u x)) ∧
        (A.symm f).val = (v : TensorL2 0 1 h)
/-- Construction on L² uses only the actual compact coefficient field. -/
def L2MultiplierContract : Prop :=
  ∀ (h g : SmoothRiemannianMetric I M) (Ω : Set M),
    IsOpen Ω → IsCompact (closure Ω) →
    ∃ A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1,
      L2Action h g Ω A ∧ L2InverseAction h g Ω A
end Pro.MovingMass
