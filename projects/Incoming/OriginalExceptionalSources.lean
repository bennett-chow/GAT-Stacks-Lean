/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
import OriginalHessianSources

/-! # Real Hessian action from exceptional logarithm control -/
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
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection


/-- Full real Hessian energy for the actual heat solution, from exceptional log energy. -/
def nativeExceptionalHessianContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ a T K : ℝ, 0 < T → 0 ≤ K → (∀ r ∈ Icc 0 T, a + r ∈ D.regular) →
    (∀ r ∈ Icc 0 T, ∀ x, -K ≤ metricScalarAt (S.family.metric (a + r)) x) →
    ∀ (u : ℝ → C^∞⟮I, M; ℝ⟯) (J : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x),
    (∀ x v, J x (J x v) = -v) →
    (∀ t ∈ D.regular, ∀ x v w,
      (S.family.metric t).inner x (J x v) (J x w) = (S.family.metric t).inner x v w) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => u s x)
      (ΔG (S.family.metric t) (u t) x) t) →
    let Q : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
      ⟨_, normGradSqFun_contMDiff (S.family.metric t) (u t).contMDiff⟩
    let A := fun t x => frobeniusSqGradVector (S.family.metric t)
      (fun y => gradFun (S.family.metric t) (u t) y) x
    let B := fun t x => rowHermitianSquare (S.family.metric t) (u t) x (J x)
    let μ := fun r => riemannianVolumeMeasure I M (S.family.metric (a + r))
    Integrable (fun x => Q a x) (μ 0) →
    slabAction S a T (fun t x => Q t x) → slabAction S a T B →
    ∀ (L : C^∞⟮I, M; ℝ⟯), exceptionalSlabBounds S a T L →
    slabAction S a T A ∧
      (∫ r, ∫ x, A (a + r) x ∂μ r ∂timeMeasure T) ≤ (∫ x, Q a x ∂μ 0) +
        K * (∫ r, ∫ x, Q (a + r) x ∂μ r ∂timeMeasure T) +
          128 * (∫ r, ∫ x, B (a + r) x ∂μ r ∂timeMeasure T)

/-- Remove the weighted cutoff hypothesis from the native Hessian theorem. -/
theorem native_exceptional_hessian {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeExceptionalHessianContract S := by
  intro hS a T K ht hk hreg hl u J hj hi hu hd Q A B μ h₀ hqi hbi L hL
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)) :=
    gradSq_joint S.family.metric D.regular_isOpen
      (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
        (G := S.family) Subset.rfl α i j) (fun t x => u t x) hu
  have hq (t : ℝ) (x : M) : 0 ≤ Q t x := metric_inner_self_nonneg (S.family.metric t) x _
  have he := native_exceptional_cutoff S hS a T hreg L hL Q hq hsm.continuousOn hqi
  exact native_hessian_action S hS a T K ht hk hreg hl u J hj hi hu hd h₀ hqi hbi he

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_exceptional_hessian))

end DifferentialGeometry.PDE.RicciFlow
end
