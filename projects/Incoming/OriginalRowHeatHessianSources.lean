/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowHeatHessian
import OriginalRowRicciActionSources

/-! # Unit source heat before choosing a pole -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- Use the same regular clock and its original terminal classes.
The heat witness is fixed before the pole, row and later times. -/
def nativeUnitHeatActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M) : Prop :=
  IsSolutionOn S →
    ∀ (r T : ℝ) (W : TopologicalSpace.Opens M),
    let μ := riemannianVolumeMeasure II M (S.family.metric r)
    ∀ k : X → Lp ℝ 2 μ, nativeRegularClock S G j r T k →
    (∀ᵐ x ∂μ, x ∈ (W : Set M)) → (∃ c ∈ Ioo r T, nativeOpenLogSlab S W c (c - r)) →
    ∀ f : M →ᵇ ℝ, (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf (S.family.metric r) x y) →
    ∃ u : ℝ → C^∞⟮II, M; ℝ⟯, nativeInteriorHeat S r T u ∧
      (∀ y : G, Tendsto (fun t => u t (j y)) (𝓝[<] T) (𝓝 (nativeRowEval μ k f y))) ∧
      (∀ t ∈ Ioo r T, ∀ x, |u t x| ≤ ‖f‖ ∧ normGradSqFun (S.family.metric t) (u t) x ≤ 1) ∧
      ∀ (a : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
        nativeFixedPoleHeat a T ν P → a ≤ r →
        ∀ s b : ℝ, r < s → s < b → b < T →
          nativeForcingSlab S s b T → nativeForcingHeat S s b T P →
          nativeHeatHessianBound S ν u s b

/-- The initial function need only be bounded and one-Lipschitz.
Reuse the heat picked for the terminal classes before quantifying over rows. -/
theorem native_unit_heat_action {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M) :
    nativeUnitHeatActionContract S G j := by
  intro hS r T W μ k hk hw ho f hf
  obtain ⟨hr, hr', hv, hl, hμ, A, L, u, hL, hu, he, hi, F, K, ht, hk'⟩ := hk
  let : IsFiniteMeasure μ := hμ
  have hprop := native_proper_lipschitz S hS r T hr hr' hv hl hμ W hw ho
    A L u hL hu he hi f hf
  have hq (t) (h : t ∈ Ioo r T) (x) : normGradSqFun (S.family.metric t) (u f t) x ≤ 1 :=
    ((hprop t h).1 x).1.trans ((hprop t h).1 x).2
  refine ⟨u f, hu f, ?_, ?_, ?_⟩
  · intro y
    have hy : nativeRowEval μ k f (y : X) = F y f := (hk'.2.1 f).2.1 y
    rw [hy]
    exact ht y f
  · intro t h x
    refine ⟨?_, hq t h x⟩
    rw [he f t h x]
    exact (native_heat_moment μ (A t) (hL t h).1 (L t x) ((hL t h).2 x) f).2.1
  intro a ν P hν ha
  exact native_row_heat_hessian S hS a T r ν P hν ha hv.1 (u f) (hu f) hq

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_unit_heat_action))

end DifferentialGeometry.PDE.RicciFlow
end
