/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.NativeL2Multiplier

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
/-- The H¹₀ action and inverse are on the full componentwise zero-trace completion. -/
def H10MultiplierContract [I.Boundaryless] : Prop :=
  ∀ (h g : SmoothRiemannianMetric I M) (Ω : Set M),
    IsOpen Ω → IsCompact (closure Ω) →
  ∀ ι : nativeH10 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1,
    IsNativeInclusion h Ω ι →
    ∃ (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
      (A₁ : nativeH10 h Ω 0 1 ≃L[ℝ] nativeH10 h Ω 0 1),
      L2Action h g Ω A ∧ L2InverseAction h g Ω A ∧
      (∀ v, ι (A₁ v) = A (ι v)) ∧
      (∀ v, ι (A₁.symm v) = A.symm (ι v))
/-- A genuine H¹ estimate from separate L² and derivative estimates. Constants come
from the geometric compact bound upstream, not from the headline hypotheses. -/
theorem combine_core_bounds {m e m' e' C : ℝ}
    (he : 0 ≤ e)
    (h0 : m' ≤ C ^ 2 * m) (h1 : e' ≤ C ^ 2 * (m + e)) :
    m' + e' ≤ (2 * C ^ 2) * (m + e) := by
  nlinarith [sq_nonneg C]

end Pro.MovingMass
