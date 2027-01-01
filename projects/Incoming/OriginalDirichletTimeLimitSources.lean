/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardTimeLimit
import OriginalDirichletSliceSources

/-! # Realization on the original relatively compact domains -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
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

/-- The integrated time remainder for the same forward gradient energy. -/
def nativeDirichletTimeLimitContract {D : RealTimeInterval}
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
      nativeForwardFixedVariation SW hT F ∧
      nativeForwardCoreVariation SW hT F ∧
      nativeForwardEndpointPairing SW hT F P ∧
      (∀ f h : L, (∀ᵐ x ∂μ, f x ≤ h x) → ∀ᵐ x ∂μ, P f x ≤ P h x) ∧
      ∃ A : ℝ, 1 ≤ A ∧ ∀ f : L, ∃ V u w,
        nativeForwardHeatPath SW hT F V u ∧ nativeForwardBalance SW hT F V u ∧
        nativeForwardRepresentative SW hT (c := c) u w ∧
        nativeForwardSliceEstimate SW hT F V u ∧
        nativeForwardTimeRemainder T (fun r =>
          Real.exp (-F.curvatureConstant * r) *
            ∫ x, normGradSqFun (SW.family.metric (c - T + r)) (w r) x
              ∂riemannianVolumeMeasure I W (SW.family.metric (c - T + r))) ∧
        nativeForwardPhysicalBalance SW hT F V u w ∧
        (∀ t ∈ Ioo 0 T, ∀ x : W,
          let g := SW.family.metric (c - T + t)
          HasDerivAt (fun r => w r x) (laplacian (LeviCivita g) g (w t) x) t) ∧
        u ⟨0, le_rfl, hT.le⟩ = f ∧ u ⟨T, hT.le, le_rfl⟩ = P f ∧ ‖V‖ ^ 2 ≤ A * ‖f‖ ^ 2 ∧
        ∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂μ, |f x| ≤ B) → ∀ t : Icc (0 : ℝ) T,
          (∀ᵐ x ∂μ, |u t x| ≤ B) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure I W (SW.family.metric (c - T + t)), |u t x| ≤ B) ∧
          ((t : ℝ) ∈ Ioo 0 T → ∀ x, |w t x| ≤ B)

/-- Recover both endpoint terms on the original heat path. -/
theorem native_dirichlet_time_limit {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeDirichletTimeLimitContract S := by
  intro hS c T hT hKD W hW _σW SW q μ L
  obtain ⟨F, P, hv, hc, hP, hord, A, hA, hf⟩ :=
    native_dirichlet_slice_comparison S hS c T hT hKD W hW
  refine ⟨F, P, hv, hc, hP, hord, A, hA, ?_⟩
  intro f
  obtain ⟨V, u, w, hp, hb, hw, hs, he, hr⟩ := hf f
  refine ⟨V, u, w, hp, hb, hw, hs, ?_, he, hr⟩
  apply native_forward_time_limit.2 T _ hT
  have hi := he.2.2.2.1
  rw [restrict_Ioo_eq_restrict_Icc] at hi
  exact IntegrableOn.continuousOn_mul (by fun_prop) hi isCompact_Icc

run_cmd do
  Lean.Elab.Command.elabCommand (← `(command| #print axioms native_dirichlet_time_limit))


end DifferentialGeometry.PDE.RicciFlow
end
