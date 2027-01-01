/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalInnerRows

/-! # One inner selection for actual geometry and transferred kernel tests -/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [SigmaCompactSpace M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [ConnectedSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

namespace CandidateCanonicalLimitWitness
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)

/-- One inner index retains the original closed row, every requested metric
jet, and any additional eventually valid finite batch of kernel/test estimates.
The latter can be obtained from compact-inner density convergence; no diagonal
or global geometric convergence is assumed here. -/
theorem exists_single_scalar_inner_comparison (n : ℕ) {k : ℕ}
    (V : ClosedPoleSlabTail W.source (2 * k + 1) 1 zero_le_one)
    {q a b ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hwin : Icc (-1 + 2 * (a / q)) (-1 + 2 * (b / q)) ⊆ (classicalSlab n).carrier)
    {K : Set M} (hK : IsCompact K) (p jmin : ℕ)
    (P : ℕ → Prop) (hP : ∀ᶠ j in atTop, P j) :
    ∃ j ≥ jmin, P j ∧
      (∀ s ∈ Icc a b,
        metricDerivNormSupOn K p (W.scalarMetricExtension n (V.offset + j) hq s)
          (scaleMetric q hq (canonicalMetricFamily g f 1 hn.1 hn.2.1 (s / q)))
          (scaleMetric (q / 2) (half_pos hq) (Diffeomorph.pullbackMetricCross
            ((pointedCanonicalSlab g f hn o n).S.family.metric 0)
            (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1
              (canonicalFlowParameter 1 (-1))).symm)) < ε) ∧
      ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧
        U ⊆ (W.scalarComparisonMap n V j).source ∧
        ∀ s : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
          (W.scalarMetricExtension n (V.offset + j) hq s).inner x v w =
            (V.scalarRecanonicalMetric ((W.tail n).offset + j) hq s).inner
              (W.scalarComparisonMap n V j x)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.scalarComparisonMap n V j) x v)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.scalarComparisonMap n V j) x w) := by
  obtain ⟨j₀, hj₀⟩ := W.scalarMetricExtension_converges n hq hwin hK p hε
  have hjet : ∀ᶠ j in atTop, ∀ s ∈ Icc a b,
      metricDerivNormSupOn K p (W.scalarMetricExtension n (V.offset + j) hq s)
        (scaleMetric q hq (canonicalMetricFamily g f 1 hn.1 hn.2.1 (s / q)))
        (scaleMetric (q / 2) (half_pos hq) (Diffeomorph.pullbackMetricCross
          ((pointedCanonicalSlab g f hn o n).S.family.metric 0)
          (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1
            (canonicalFlowParameter 1 (-1))).symm)) < ε := by
    filter_upwards [eventually_ge_atTop j₀] with j hj
    exact hj₀ (V.offset + j) (by omega)
  have hgeom := W.scalarMetricExtension_agrees_closed_row n V hq hK
  obtain ⟨j, hj, hPj, hjetj, hgeomj⟩ :=
    ((eventually_ge_atTop jmin).and (hP.and (hjet.and hgeom))).exists
  exact ⟨j, hj, hPj, hjetj, hgeomj⟩

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
