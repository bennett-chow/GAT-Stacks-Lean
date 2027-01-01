/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction
import OriginalHermitianSources

/-! # Real Hessian action of scalar heat -/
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


/-- Full real Hessian energy for the actual heat solution, with a good initial clock. -/
def nativeHessianActionContract {D : RealTimeInterval}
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
    slabLogCutoffs S a T Q →
    slabAction S a T A ∧
      (∫ r, ∫ x, A (a + r) x ∂μ r ∂timeMeasure T) ≤ (∫ x, Q a x ∂μ 0) +
        K * (∫ r, ∫ x, Q (a + r) x ∂μ r ∂timeMeasure T) +
          128 * (∫ r, ∫ x, B (a + r) x ∂μ r ∂timeMeasure T)

open DifferentialGeometry.Analysis
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction
open private rowQ_time rowW_cont rowH_nn from RicciFlow.Geometry.Flow.RicciFlow.NativeRowBochner

private lemma zero_action {X : Type*} [MeasurableSpace X] (μ : ℝ → Measure X)
    (a T : ℝ) (A : ℝ → X → ℝ) (hz : ∀ t x, A t x = 0) {C : ℝ} (hc : 0 ≤ C) :
    ((∀ᵐ r ∂timeMeasure T, Integrable (A (a + r)) (μ r)) ∧
      Integrable (fun r => ∫ x, A (a + r) x ∂μ r) (timeMeasure T)) ∧
      (∫ r, ∫ x, A (a + r) x ∂μ r ∂timeMeasure T) ≤ C := by
  have hz' (t : ℝ) : A t = fun _ => 0 := funext (hz t)
  simp [hz', hc]

/-- Application on the original carrier, with no a priori full real Hessian action. -/
theorem native_hessian_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeHessianActionContract S := by
  intro hS a T K ht hk hreg hl u J hj hi hu hd Q A B μ h₀ hqi hbi hcut
  have hq (t : ℝ) (x : M) : 0 ≤ Q t x :=
    metric_inner_self_nonneg (S.family.metric t) x _
  have hb (t : ℝ) (x : M) : 0 ≤ B t x := by
    dsimp only [B, rowHermitianSquare]
    exact Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg _ _ _
  by_cases he : Module.finrank ℝ E = 0
  · have hz (t : ℝ) (x : M) : A t x = 0 := by
      have : IsEmpty (Fin (Module.finrank ℝ E)) := he.symm ▸ Fin.isEmpty'
      exact Finset.sum_of_isEmpty _
    refine zero_action μ a T A hz ?_
    exact add_nonneg (add_nonneg (integral_nonneg (hq a))
      (mul_nonneg hk (integral_nonneg fun _ => integral_nonneg (hq _))))
        (mul_nonneg (by norm_num) (integral_nonneg fun _ => integral_nonneg (hb _)))
  have : NeZero (Module.finrank ℝ E) := ⟨he⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)) :=
    gradSq_joint S.family.metric D.regular_isOpen
      (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
        (G := S.family) Subset.rfl α i j) (fun t x => u t x) hu
  have htime := rowQ_time S hS u hu hd
  have hcont := rowW_cont S hS Q A hsm htime
  refine native_log_spacetime_action S hS a T K ht hk hreg hl Q A B hsm hcont htime hq
    (fun t x => rowH_nn (S.family.metric t) (u t) x) hb ?_ h₀ hqi hbi hcut
  intro t hr χ hs N hn
  have hca := slice_cont hcont hr
  exact native_log_gradient_green (S.family.metric t) (u t) χ hs J hj (hi t hr)
    N (zero_lt_one.trans_le hn) hca

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_hessian_action))

end DifferentialGeometry.PDE.RicciFlow
end
