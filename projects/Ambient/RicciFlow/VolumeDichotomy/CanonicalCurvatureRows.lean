/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InnerCurvatureTransfer

/-! Actual scalar-canonical source curvature convergence from the original
candidate convergence, retaining both closed-row offsets and the exact map. -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


namespace CandidateCanonicalLimitWitness
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)

/-- The curvature convergence belongs to the actual doubly rescaled source
rows, uniformly throughout any fixed compact spatial window. -/
theorem scalar_inner_curvature_uniform (n : ℕ) {q h : ℝ} (hq : 0 < q)
    (hh : h ≤ q / 2) (hh₀ : 0 < h)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one)
    {C : Set M} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    let d := 2 * scalarSourceDepth n q + 1
    let Φ := W.scalarComparisonMap d V
    let G := localSignScaledMetric hn q hq
    let g' := fun j => V.scalarRecanonicalMetric ((W.tail d).offset+j) hq
    ∀ᶠ j in atTop, ∀ s ∈ Icc (-((n : ℝ)+1)) h, ∀ x ∈ C,
      x ∈ (Φ j).source ∧
      |metricScalarAt (g' j s) (Φ j x) - metricScalarAt (G s) x| < ε ∧
      ∀ u v w z : TangentSpace 𝓘(ℝ, E) x,
        (G s).inner x u u = 1 → (G s).inner x v v = 1 →
        (G s).inner x w w = 1 → (G s).inner x z z = 1 →
        |metricRm04StandardAt (g' j s) (Φ j x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x u)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x w)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x z) -
          metricRm04StandardAt (G s) x u v w z| < ε := by
  intro d Φ G g'
  let D := RealTimeInterval.infiniteOpen q 0 hq
  have hSol := scalarBlowupMetric_isSolutionOn hn hq D (fun _ hs => hs)
  have hreg : Icc (-((n : ℝ)+1)) h ⊆ D.regular := by
    intro s hs
    exact hs.2.trans_lt (hh.trans_lt (half_lt_self hq))
  exact (W.scalarKernelComparison n hq hh V).eventually_closed_scalar_Rm_lt
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (hSol.smoothMetric.metricCLMSection_contMDiffOn hreg) hC hε
/-- The curvature convergence belongs to the actual doubly rescaled source
rows, uniformly throughout any fixed compact spatial window. -/
theorem scalar_inner_curvature_bounded_uniform (n : ℕ) {q h : ℝ} (hq : 0 < q)
    (hh : h ≤ q / 2) (hh₀ : 0 < h)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one)
    {C : Set M} (hC : IsCompact C) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    let d := 2 * scalarSourceDepth n q + 1
    let Φ := W.scalarComparisonMap d V
    let G := localSignScaledMetric hn q hq
    let g' := fun j => V.scalarRecanonicalMetric ((W.tail d).offset+j) hq
    ∀ᶠ j in atTop, ∀ s ∈ Icc (-((n : ℝ)+1)) h, ∀ x ∈ C,
      x ∈ (Φ j).source ∧
      |metricScalarAt (g' j s) (Φ j x) - metricScalarAt (G s) x| < ε ∧
      ∀ v : Fin 4 → TangentSpace 𝓘(ℝ, E) x,
        (∀ k, (G s).inner x (v k) (v k) ≤ B) →
        |metricRm04StandardAt (g' j s) (Φ j x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 0))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 1))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 2))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 3)) -
          metricRm04StandardAt (G s) x (v 0) (v 1) (v 2) (v 3)| < ε := by
  intro d Φ G g'
  let D := RealTimeInterval.infiniteOpen q 0 hq
  have hSol := scalarBlowupMetric_isSolutionOn hn hq D (fun _ hs => hs)
  have hreg : Icc (-((n : ℝ)+1)) h ⊆ D.regular := by
    intro s hs
    exact hs.2.trans_lt (hh.trans_lt (half_lt_self hq))
  exact (W.scalarKernelComparison n hq hh V).eventually_closed_scalar_Rm_bounded_lt
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (hSol.smoothMetric.metricCLMSection_contMDiffOn hreg) hC hB hε
set_option maxHeartbeats 2000000 in
-- Reindexing the dependent closed-metric and tangent-map expressions needs extra elaboration.
/-- The curvature convergence belongs to the actual doubly rescaled source
rows, uniformly throughout any fixed compact spatial window. -/
theorem scalar_inner_curvature_bounded_original_uniform (n : ℕ) {q h : ℝ} (hq : 0 < q)
    (hh : h ≤ q / 2) (hh₀ : 0 < h)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one)
    {C : Set M} (hC : IsCompact C) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    let d := 2 * scalarSourceDepth n q + 1
    let Φ := fun i => W.scalarComparisonMap d V (i-(W.tail d).offset)
    let G := localSignScaledMetric hn q hq
    let g' := fun i => V.scalarRecanonicalMetric i hq
    ∀ᶠ j in atTop, ∀ s ∈ Icc (-((n : ℝ)+1)) h, ∀ x ∈ C,
      x ∈ (Φ j).source ∧
      |metricScalarAt (g' j s) (Φ j x) - metricScalarAt (G s) x| < ε ∧
      ∀ v : Fin 4 → TangentSpace 𝓘(ℝ, E) x,
        (∀ k, (G s).inner x (v k) (v k) ≤ B) →
        |metricRm04StandardAt (g' j s) (Φ j x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 0))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 1))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 2))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 3)) -
          metricRm04StandardAt (G s) x (v 0) (v 1) (v 2) (v 3)| < ε := by
  intro d Φ G g'
  let P (i j : ℕ) : Prop :=
    ∀ s ∈ Icc (-((n : ℝ)+1)) h, ∀ x ∈ C,
      x ∈ (W.scalarComparisonMap d V j).source ∧
      |metricScalarAt (g' i s) (W.scalarComparisonMap d V j x) - metricScalarAt (G s) x| < ε ∧
      ∀ v : Fin 4 → TangentSpace 𝓘(ℝ, E) x,
        (∀ k, (G s).inner x (v k) (v k) ≤ B) →
        |metricRm04StandardAt (g' i s) (W.scalarComparisonMap d V j x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.scalarComparisonMap d V j) x (v 0))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.scalarComparisonMap d V j) x (v 1))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.scalarComparisonMap d V j) x (v 2))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.scalarComparisonMap d V j) x (v 3)) -
          metricRm04StandardAt (G s) x (v 0) (v 1) (v 2) (v 3)| < ε
  have hc : ∀ᶠ j in atTop, P ((W.tail d).offset+j) j :=
    W.scalar_inner_curvature_bounded_uniform n hq hh hh₀ V hC hB hε
  have hp : ∀ᶠ i in atTop, P i (i-(W.tail d).offset) := by
    obtain ⟨J,hJ⟩ := eventually_atTop.1 hc
    filter_upwards [eventually_ge_atTop ((W.tail d).offset+J)] with i hi
    have hj := hJ (i-(W.tail d).offset) (by omega)
    have heq : (W.tail d).offset + (i-(W.tail d).offset) = i := by omega
    exact (congrArg (fun k => P k (i-(W.tail d).offset)) heq).mp hj
  exact hp
end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
