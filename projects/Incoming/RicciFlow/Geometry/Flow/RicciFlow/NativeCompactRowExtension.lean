/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLateVolume
import RicciFlow.Geometry.Flow.RicciFlow.NativeDensityControl

/-! # Preserve the field across a change of regular interval -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Return a common row from a narrower regular interval to the original
flow. Only the open regularity set of a scalar trial may shrink. -/
def nativeCompactRowExtensionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (D' : RealTimeInterval) (k : ℝ → Sc) (c τ : ℝ), Ioc (c - τ) c ⊆ D'.regular →
    nativeProperCompactRow (S.timeRestrict D') k c τ → nativeProperCompactRow S k c τ

/-- Keep the weights, vector densities, contractions and scalar paths literally unchanged. -/
theorem native_compact_row_extension {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeCompactRowExtensionContract S := by
  intro D' k c τ ht h
  obtain ⟨w, hw, W, hw', hF⟩ := h
  refine ⟨w, hw, W, hw', ?_⟩
  intro r hr s
  obtain ⟨F, hf, hs, hu⟩ := hF r hr
  refine ⟨F, hf, hs, ?_⟩
  intro f hc u htrial
  refine hu f hc u ?_
  have hsub : Ioc s c ⊆ D'.regular :=
    fun _ h => ht ⟨(sub_lt_sub_left hr.2 c).trans h.1, h.2⟩
  obtain ⟨K, V, N, A, hk, hv, hn, ha, U, ho, _, hi, hm, he, hrest⟩ := htrial
  exact ⟨K, V, N, A, hk, hv, hn, ha, U ∩ D'.regular, ho.inter D'.regular_isOpen,
    inter_subset_right, subset_inter hi hsub,
    hm.mono (prod_mono inter_subset_left Subset.rfl), fun t h => he t h.1, hrest⟩

end DifferentialGeometry.PDE.RicciFlow
end
