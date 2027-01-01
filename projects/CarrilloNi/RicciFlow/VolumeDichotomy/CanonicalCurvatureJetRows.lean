/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InnerCurvatureJetConvergence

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

/-- All intrinsic curvature derivative norms converge uniformly on compact
windows of the actual doubly scaled source, at the original comparison maps. -/
theorem scalar_inner_curvature_derivative_uniform (n : ℕ) {q h : ℝ} (hq : 0 < q)
    (hh : h ≤ q / 2) (hh₀ : 0 < h)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one)
    {C : Set M} (hC : IsCompact C) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let d := 2 * scalarSourceDepth n q + 1
    let Φ := W.scalarComparisonMap d V
    ∀ᶠ j in atTop, ∀ s ∈ Icc (-((n : ℝ)+1)) h, ∀ x ∈ C,
      x ∈ (Φ j).source ∧
      |curvDerivNorm p (V.scalarRecanonicalMetric ((W.tail d).offset+j) hq s) (Φ j x)-
        curvDerivNorm p (localSignScaledMetric hn q hq s) x| < ε := by
  intro d Φ
  let D := RealTimeInterval.infiniteOpen q 0 hq
  have hSol := scalarBlowupMetric_isSolutionOn hn hq D (fun _ hs => hs)
  have hreg : Icc (-((n : ℝ)+1)) h ⊆ D.regular := by
    intro s hs
    exact hs.2.trans_lt (hh.trans_lt (half_lt_self hq))
  exact (W.scalarKernelComparison n hq hh V).eventually_closed_curvature_derivative_abs_sub_lt
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (hSol.smoothMetric.metricCLMSection_contMDiffOn hreg) hC p hε

/-- The all-order norm convergence is on all sufficiently late original
physical columns, with the exact offset subtraction in the true map. -/
theorem scalar_inner_curvature_derivative_original_uniform (n : ℕ) {q h : ℝ} (hq : 0 < q)
    (hh : h ≤ q / 2) (hh₀ : 0 < h)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one)
    {C : Set M} (hC : IsCompact C) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let d := 2 * scalarSourceDepth n q + 1
    let Φ := fun i => W.scalarComparisonMap d V (i-(W.tail d).offset)
    ∀ᶠ i in atTop, ∀ s ∈ Icc (-((n : ℝ)+1)) h, ∀ x ∈ C,
      x ∈ (Φ i).source ∧
      |curvDerivNorm p (V.scalarRecanonicalMetric i hq s) (Φ i x)-
        curvDerivNorm p (localSignScaledMetric hn q hq s) x| < ε := by
  intro d Φ
  let P (i j : ℕ) : Prop := ∀ s ∈ Icc (-((n : ℝ)+1)) h, ∀ x ∈ C,
    x ∈ (W.scalarComparisonMap d V j).source ∧
    |curvDerivNorm p (V.scalarRecanonicalMetric i hq s) (W.scalarComparisonMap d V j x)-
      curvDerivNorm p (localSignScaledMetric hn q hq s) x| < ε
  have hc : ∀ᶠ j in atTop, P ((W.tail d).offset+j) j :=
    W.scalar_inner_curvature_derivative_uniform n hq hh hh₀ V hC p hε
  have hp : ∀ᶠ i in atTop, P i (i-(W.tail d).offset) := by
    obtain ⟨J,hJ⟩ := eventually_atTop.1 hc
    filter_upwards [eventually_ge_atTop ((W.tail d).offset+J)] with i hi
    have hj := hJ (i-(W.tail d).offset) (by omega)
    have heq : (W.tail d).offset+(i-(W.tail d).offset)=i := by omega
    exact (congrArg (fun k => P k (i-(W.tail d).offset)) heq).mp hj
  exact hp
end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
