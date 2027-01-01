/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Solution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs

/-!
# Actual canonical rescaled soliton flow sequences

The canonical steady or shrinking flow, positive parabolic rescaling, and
restriction to the common backward ray define a canonical `PointedFlowSeq`.
The underlying manifolds and basepoints are unchanged, and the terminal metric
is the scaled original metric. Source: CFSZ arXiv:1903.09181v2, Sections 2.4–2.5.
-/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry Curvature Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle PointedFlowData.topology
  PointedFlowData.charted PointedFlowData.smooth PointedFlowData.t2
  PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

/-- Canonical steady or shrinking soliton flows, centered at `p i` and
parabolically rescaled by `c i`, on the common backward ray. -/
def canonicalRescaledPointedFlowSeq
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ) (hσ : 0 ≤ σ)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f σ)
    (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) : PointedFlowSeq I := by
  let D := RealTimeInterval.infiniteClosed 0 0 le_rfl
  let S₀ := canonicalSolutionOn g f σ hg hsol D
  have hD : D.carrier ⊆ canonicalTimeDomain σ := by
    intro t ht
    apply mem_canonicalTimeDomain_iff.mpr
    change t ≤ 0 at ht
    have := mul_nonpos_of_nonneg_of_nonpos hσ ht
    linarith
  have hS₀ := canonicalSolutionOn_isSolutionOn g f σ hg hsol D hD
  refine { D := D, term := fun i => {
    M := M
    basepoint := p i
    S := (parabolicSolution S₀ 0 (c i) (hc i)
      (by change (0 : ℝ) ≤ 0; exact le_rfl)).timeRestrict D
    isSolution := ?_ } }
  apply isSolutionOn_timeRestrict (parabolicSolution_isSolutionOn S₀ hS₀ 0 (c i) (hc i) _)
  · intro t ht
    change 0 + t / c i ≤ 0
    simpa only [zero_add] using div_nonpos_of_nonpos_of_nonneg ht (hc i).le
  · intro t ht
    change 0 + t / c i < 0
    simpa only [zero_add] using div_neg_of_neg_of_pos ht (hc i)

variable (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ) (hσ : 0 ≤ σ)
  (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f σ)
  (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)

/-- The sequence uses the actual parabolic metric, with no change of spatial map. -/
theorem canonicalRescaledPointedFlowSeq_metric (i : ℕ) (t : ℝ) :
    ((canonicalRescaledPointedFlowSeq g f σ hσ hg hsol p c hc).term i).S.base.metric t =
      scaleMetric (c i) (hc i) (canonicalMetricFamily g f σ hg hsol (t / c i)) := by
  change scaleMetric (c i) (hc i) (canonicalMetricFamily g f σ hg hsol (0 + t / c i)) = _
  rw [zero_add]

/-- Its terminal metric is exactly the scaled original metric. -/
theorem canonicalRescaledPointedFlowSeq_metric_zero (i : ℕ) :
    ((canonicalRescaledPointedFlowSeq g f σ hσ hg hsol p c hc).term i).S.base.metric 0 =
      scaleMetric (c i) (hc i) g := by
  rw [canonicalRescaledPointedFlowSeq_metric, zero_div, canonicalMetricFamily_zero]

/-- The terminal pointed sequence has exactly the scaled original metrics and
prescribed centers, so it can be used directly for compact-core transport. -/
theorem canonicalRescaledPointedFlowSeq_atZero :
    (canonicalRescaledPointedFlowSeq g f σ hσ hg hsol p c hc).atZero =
      (⟨fun i => {
        M := M
        metric := scaleMetric (c i) (hc i) g
        basepoint := p i }⟩ : PointedRiemannianSeq I) := by
  unfold PointedFlowSeq.atZero PointedFlowSeq.atTime
  congr 1
  funext i
  change ({ M := M
            metric := scaleMetric (c i) (hc i)
              (canonicalMetricFamily g f σ hg hsol (0 + 0 / c i))
            basepoint := p i } :
      PointedRiemannianManifold I) = _
  rw [zero_div, zero_add, canonicalMetricFamily_zero]

end DifferentialGeometry.PDE.RicciFlow.Soliton
