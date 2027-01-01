/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Context.VectorMass
import DifferentialGeometry.Analysis.FunctionalAnalysis.BilinearCoercivity
/-! Compact-cylinder constants are outputs, and need not be exhaustion-uniform. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingHodge
open Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩

/-- Actual metric comparison on the same compact cylinder, including arbitrary dimension. -/
def CompactMetricContract : Prop :=
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ D.regular →
  ∀ K : Set M, IsCompact K → ∃ C : ℝ, 1 ≤ C ∧
    ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
      C⁻¹ * (S.base.metric a).inner x v v ≤ (S.base.metric t).inner x v v ∧
      (S.base.metric t).inner x v v ≤ C * (S.base.metric a).inner x v v
/-- The old finite-core positivity theorem already supplies uniform mass coercivity. -/
theorem finite_mass_coercivity
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn D G.metric) {K : Set ℝ}
    (hK : IsCompact K) (hreg : K ⊆ D.regular)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : VectorField I M))
    (hJi : Function.Injective J) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ K, ∀ v : V,
      c * ‖v‖ ^ 2 ≤ vectorGalerkinMass (G.metric t) J hJ v v := by
  exact exists_pos_mul_norm_sq_le_vectorGalerkinMass hG hK hreg J hJ hJi
end Pro.MovingHodge
