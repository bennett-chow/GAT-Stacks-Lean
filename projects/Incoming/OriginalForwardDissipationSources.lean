/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardDissipation
import OriginalProjectedSmoothSources

/-! # Realization on the original relatively compact domains -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The actual endpoint transpose and the whole path on each open subset. -/
def nativeOpenForwardDissipationContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (W : TopologicalSpace.Opens M), IsCompact (closure (W : Set M)) →
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let SW := solutionOnRestrictOpen S W
    let q := SW.family.metric c
    let μ := riemannianVolumeMeasure I W q
    let L := Lp ℝ 2 μ
    ∃ (F : NativeSlabEvolution (c := c) SW hT) (P : L →L[ℝ] L),
      nativeForwardEndpointPairing SW hT F P ∧
      (∀ f h : L, (∀ᵐ x ∂μ, f x ≤ h x) → ∀ᵐ x ∂μ, P f x ≤ P h x) ∧
      ∃ A : ℝ, 1 ≤ A ∧ ∀ f : L, ∃ V u,
        nativeForwardHeatPath SW hT F V u ∧ nativeForwardBalance SW hT F V u ∧
        u ⟨0, le_rfl, hT.le⟩ = f ∧ u ⟨T, hT.le, le_rfl⟩ = P f ∧ ‖V‖ ^ 2 ≤ A * ‖f‖ ^ 2

/-- Select the same path as the positive transpose before applying the energy theorem. -/
theorem native_open_forward_dissipation {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeOpenForwardDissipationContract S := by
  intro hS c T hT hKD W hW _σW SW q μ L
  obtain ⟨FS, _⟩ := exists_native_coherent_proper_evolution_family S hS hT hKD
  let F := FS ⟨W, hW⟩
  have hSW : IsSolutionOn SW := isSolutionOn_restrictOpen S hS W
  obtain ⟨P, hP, _, hord, _, A, hA, hf⟩ :=
    exists_native_positive_forward_operator SW hSW hT hKD F
  refine ⟨F, P, hP, hord, A, hA, ?_⟩
  intro f
  obtain ⟨V, u, p, ⟨hV, huc, h0, ha, _, _, _, hp, hd⟩, hT'⟩ := hf f
  have hpath : nativeForwardHeatPath SW hT F V u := by
    refine ⟨huc, ha, p, fun t ht b => (hp t ht b).2, ?_⟩
    filter_upwards [hd] with t ht
    exact fun b => (ht b).2
  exact ⟨V, u, hpath, native_forward_dissipation SW hSW c T hT hKD F V u hpath,
    h0, hT', hV⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_open_forward_dissipation))

end DifferentialGeometry.PDE.RicciFlow
end
