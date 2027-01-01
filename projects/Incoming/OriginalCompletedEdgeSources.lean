/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompletedEdge
import OriginalHeatEdgeSources

/-! # Completed variance estimate from regular heat -/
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

/-- Construct the unique family at a fixed source from proper heat.
All bounded measurable tests use those same densities. -/
def nativeProjectedHeatContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X Q : Type*} [MetricSpace X] [MetricSpace Q] (j : G → M) (i : G → X) (p : X → Q) : Prop :=
  IsSolutionOn S → DenseRange i → LipschitzWith 1 p →
  ∀ s T : ℝ, s < T → nativeVarianceGeometry S s T →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
    IsFiniteMeasure μ →
    ∀ (A : ℝ → ℝ) (K : ℝ), Tendsto A (𝓝[<] T) (𝓝 K) →
      (∀ r ∈ Ioo s T, 0 ≤ A r) →
      (∀ x y, ∃ l : ℝ → ℝ, Tendsto l (𝓝[<] T) (𝓝 (dist (p (i x)) (p (i y)))) ∧
        ∀ᶠ r in 𝓝[<] T, 0 ≤ l r ∧
          riemannianEDistOf (S.family.metric r) (j x) (j y) ≤ ENNReal.ofReal (l r)) →
      ∀ (L : ℝ → M → (M →ᵇ ℝ) →ₗ[ℝ] ℝ) (u : (M →ᵇ ℝ) → ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
        (∀ r ∈ Ioo s T, ∀ x, nativeHeatFunctional μ (A r) (L r x)) →
        (∀ f, nativeInteriorHeat S s T (u f)) →
        (∀ f, ∀ r ∈ Ioo s T, ∀ x, u f r x = L r x f) →
        ∀ F : G → (M →ᵇ ℝ) → ℝ,
          (∀ y f, Tendsto (fun r => u f r (j y)) (𝓝[<] T) (𝓝 (F y f))) →
          ∃! k : X → Lp ℝ 2 μ,
            nativeHeatRowFamily μ i K (T - s) F k ∧ nativeProjectedEdge μ p (T - s) k

/-- Uniqueness refers to the original physical class family. The projected
edge is a consequence for that same family at every completed pair. -/
theorem native_projected_heat {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X Q : Type*} [MetricSpace X] [MetricSpace Q] (j : G → M) (i : G → X) (p : X → Q) :
    nativeProjectedHeatContract S j i p := by
  intro hS hi hp s T hs hg
  dsimp only
  intro hμ A K ht hA hd L u hL hu he F hf
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
  have hpair (x y : G) : dist (p (i x)) (p (i y)) ≤ dist (i x) (i y) := by
    simpa using hp.dist_le_mul (i x) (i y)
  obtain ⟨k, hk, hk'⟩ := native_regular_to_rows S j i hS hi s T hs hg hμ A K ht hA
    (fun x y => by
      obtain ⟨l, hl, h⟩ := hd x y
      exact ⟨l, _, hl, hpair x y, h⟩) L u hL hu he F hf
  refine ⟨k, ⟨hk, ?_⟩, fun l h => hk' l h.1⟩
  apply native_completed_edge μ i p hi hp.continuous K (T - s) F k (sub_pos.mpr hs) hk
  intro x y
  obtain ⟨l, hl, h⟩ := hd x y
  exact native_regular_edge S j hS s T hs hg hμ A L u
    (fun r hr => ⟨hA r hr, hL r hr⟩) hu he F hf x y l _ hl h

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_projected_heat))

end DifferentialGeometry.PDE.RicciFlow
end
