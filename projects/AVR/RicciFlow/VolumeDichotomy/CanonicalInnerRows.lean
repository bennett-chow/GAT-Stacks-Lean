/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InnerSourceAlignment

/-! # The scalar inner comparisons use the actual positive-pole closed row -/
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

/-- The common comparison map at the same original source index as the
positive-pole row, with the fixed canonical old-time-minus-one gauge. -/
def scalarComparisonMap (n : ℕ) {k : ℕ}
    (V : ClosedPoleSlabTail W.source (2 * k + 1) 1 zero_le_one) (j : ℕ) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞ :=
  recenteredComparisonMap
    (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1
      (canonicalFlowParameter 1 (-1))).symm
    (W.commonMaps ((W.tail n).offset + (V.offset + j)))

/-- The convergent scalar metric extensions are the actual positive-pole
closed metrics on eventual open neighborhoods of every fixed compact. The
kernel pole is therefore evaluated in the same geometric comparison row. -/
theorem scalarMetricExtension_agrees_closed_row (n : ℕ) {k : ℕ}
    (V : ClosedPoleSlabTail W.source (2 * k + 1) 1 zero_le_one)
    {q : ℝ} (hq : 0 < q) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ j in atTop, ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧
      U ⊆ (W.scalarComparisonMap n V j).source ∧
      ∀ s : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
        (W.scalarMetricExtension n (V.offset + j) hq s).inner x v w =
          (V.scalarRecanonicalMetric ((W.tail n).offset + j) hq s).inner
            (W.scalarComparisonMap n V j x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.scalarComparisonMap n V j) x v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.scalarComparisonMap n V j) x w) := by
  let D := (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1
    (canonicalFlowParameter 1 (-1))).symm
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    (W.metricExtension_agrees_closed_source n (hK.image D.continuous))
  filter_upwards [eventually_ge_atTop j₀] with j hj
  obtain ⟨O, hO, hKO, hOs, hm⟩ := hj₀ (V.offset + j) (by omega)
  let U : Set M := D ⁻¹' O
  have hUs : U ⊆ (W.scalarComparisonMap n V j).source := by
    intro x hx
    exact (mem_recenteredComparisonMap_source D _ x).mpr (hOs hx)
  refine ⟨U, hO.preimage D.continuous, (fun x hx => hKO (mem_image_of_mem D hx)),
    hUs, ?_⟩
  intro s x hx v w
  have hmap := mfderiv_recenteredComparisonMap D
    (W.commonMaps ((W.tail n).offset + (V.offset + j))) (hUs hx)
  have hmetric := hm (-1 + 2 * (s / q)) (D x) hx
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D x w)
  rw [scalarRecanonicalMetric_eq_old_row (W.tail n) V j hq s]
  change (scaleMetric (q / 2) (half_pos hq)
    (Diffeomorph.pullbackMetricCross
      (W.metricExtension n (V.offset + j) (-1 + 2 * (s / q))) D)).inner x v w = _
  rw [scaleMetric_inner, Diffeomorph.pullbackMetricCross_inner]
  rw [hmetric]
  dsimp only [D] at hmap
  simp only [scalarComparisonMap]
  rw [hmap]
  rfl

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
