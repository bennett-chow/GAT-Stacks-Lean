/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntrinsicHeat
import OriginalVarianceUpperSources

/-! # Fixed-source terminal heat on a dense regular set -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pass along proper times at a fixed source. The limiting regular-pair
distance need only be bounded above by the distance used for completion.
The second moment bound may vary with time. -/
def nativeTerminalEvaluationContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X : Type*} [MetricSpace X] (j : G → M) (i : G → X) : Prop :=
  IsSolutionOn S → DenseRange i → ∀ s T : ℝ, s < T → nativeVarianceGeometry S s T →
    ∀ u v, nativeInteriorHeat S s T u → nativeInteriorHeat S s T v →
      (∀ r ∈ Ioo s T, ∀ x, u r x ^ 2 ≤ v r x) →
      ∀ B : ℝ, 0 ≤ B → (∀ r ∈ Ioo s T, ∀ x, |u r x| ≤ B) →
      ∀ (a : ℝ → ℝ) (A : ℝ), Tendsto a (𝓝[<] T) (𝓝 A) →
      (∀ᶠ r in 𝓝[<] T, 0 ≤ a r ∧ ∀ x, v r x ≤ a r ^ 2) →
      (∀ x y, ∃ (l : ℝ → ℝ) (δ : ℝ), Tendsto l (𝓝[<] T) (𝓝 δ) ∧
        δ ≤ dist (i x) (i y) ∧ ∀ᶠ r in 𝓝[<] T, 0 ≤ l r ∧
          riemannianEDistOf (S.family.metric r) (j x) (j y) ≤ ENNReal.ofReal (l r)) →
      ∀ f : G → ℝ, (∀ x, Tendsto (fun r => u r (j x)) (𝓝[<] T) (𝓝 (f x))) →
      ∃! F : C(X, ℝ), (∀ x, F (i x) = f x) ∧
        ∀ x y, |F x - F y| ≤ A / Real.sqrt (2 * (T - s)) * dist x y

/-- Proper-time estimates suffice. No differentiability at a completed
point and no reverse inequality between the distances is used. -/
theorem native_terminal_evaluation {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X : Type*} [MetricSpace X] (j : G → M) (i : G → X) :
    nativeTerminalEvaluationContract S j i := by
  intro hS hi s T hs hG u v hu hv hj B hb hB a A ha hbound hd f hf
  have hrev := native_log_variance S hS s T hG u v hu hv hj B hb hB
  have hp : 0 ≤ A := ge_of_tendsto ha (hbound.mono fun _ h => h.1)
  have hc := div_nonneg hp (Real.sqrt_nonneg (2 * (T - s)))
  apply native_dense_heat i hi f _ hc
  intro x y
  obtain ⟨l, δ, hl, hδ, hd'⟩ := hd x y
  have hlim : Tendsto (fun r => Real.sqrt (2 * (r - s))) (𝓝[<] T)
      (𝓝 (Real.sqrt (2 * (T - s)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const s |>.const_mul 2)
  have hn := (Real.sqrt_pos.mpr (mul_pos two_pos (sub_pos.mpr hs))).ne'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hδ hc)
  refine le_of_tendsto_of_tendsto ((hf x).sub (hf y)).abs ((ha.div hlim hn).mul hl) ?_
  filter_upwards [Ioo_mem_nhdsLT hs, hbound, hd'] with r hr hbr hdist
  exact native_intrinsic_heat (S.family.metric r) (r - s) (a r) (sub_pos.mpr hr.1) hbr.1
    (u r) (v r) ((u r).contMDiff.of_le (by decide)) (hrev r hr) hbr.2
    (j x) (j y) (l r) hdist.1 hdist.2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_terminal_evaluation))

end DifferentialGeometry.PDE.RicciFlow
end
