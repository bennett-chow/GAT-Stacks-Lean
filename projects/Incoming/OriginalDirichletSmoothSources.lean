/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGluing
import OriginalDirichletChartSources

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

/-- The same variational solution with a unique smooth interior representative. -/
def nativeDirichletSmoothHeatContract {D : RealTimeInterval}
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
      ∃ A : ℝ, 1 ≤ A ∧ ∀ f : L, ∃ V u w,
        nativeForwardHeatPath SW hT F V u ∧ nativeForwardBalance SW hT F V u ∧
        nativeForwardRepresentative SW hT (c := c) u w ∧
        u ⟨0, le_rfl, hT.le⟩ = f ∧ u ⟨T, hT.le, le_rfl⟩ = P f ∧ ‖V‖ ^ 2 ≤ A * ‖f‖ ^ 2 ∧
        ∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂μ, |f x| ≤ B) → ∀ t : Icc (0 : ℝ) T,
          (∀ᵐ x ∂μ, |u t x| ≤ B) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I W (SW.family.metric (c - T + t)), |u t x| ≤ B) ∧
          ((t : ℝ) ∈ Ioo 0 T → ∀ x, |w t x| ≤ B)

/-- Keep one chronological trajectory and all of its traces on the original domain. -/
theorem native_dirichlet_smooth_heat {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeDirichletSmoothHeatContract S := by
  intro hS c T hT hKD W hW _σW SW q μ L
  obtain ⟨F, P, hP, hord, A, hA, hf⟩ := native_dirichlet_chart_heat S hS c T hT hKD W hW
  refine ⟨F, P, hP, hord, A, hA, ?_⟩
  intro f
  obtain ⟨V, u, hpath, hbal, hchart, h0, hterm, hV, hrange⟩ := hf f
  obtain ⟨w, hw⟩ := native_forward_gluing SW c T hT u hchart
  refine ⟨V, u, w, hpath, hbal, hw, h0, hterm, hV, ?_⟩
  intro B hB hb t
  obtain ⟨h1, h2⟩ := hrange B hB hb t
  refine ⟨h1, h2, ?_⟩
  intro ht
  apply (hw.2 t ht).2.2.2.2 B
  simpa only [projIcc_of_mem hT.le t.property] using h1

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_dirichlet_smooth_heat))

end DifferentialGeometry.PDE.RicciFlow
end
