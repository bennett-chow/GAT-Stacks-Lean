/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalInnerMetric
import RicciFlow.VolumeDichotomy.InnerMetricSourceIdentity

/-! # Exact closed-source identities for the common comparison maps -/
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

/-- The common maps exhaust the original model, independently of which old
slab is used to estimate their jets. -/
theorem commonMaps_source_exhausts (n : ℕ) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ j in atTop, K ⊆ (W.commonMaps j).source := by
  obtain ⟨j₀, hj₀⟩ := (W.maps n).source_subset hK
  filter_upwards [eventually_ge_atTop ((W.tail n).offset + j₀)] with j hj
  have ho : (W.tail n).offset ≤ j := by omega
  have hk : j₀ ≤ j - (W.tail n).offset := by omega
  have hs := hj₀ (j - (W.tail n).offset) hk
  change K ⊆ ((W.maps n).partialDiffeomorph (j - (W.tail n).offset)).source at hs
  rw [W.common, Nat.add_sub_of_le ho] at hs
  exact hs

/-- On eventual open neighborhoods of every compact, the metric extension is
exactly the actual original closed source under the common comparison map,
including the original source time and blow-up scale. This equality holds for
all times, and hence identifies every local differential operator as well. -/
theorem metricExtension_agrees_closed_source (n : ℕ) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ j in atTop, ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧
      U ⊆ (W.commonMaps ((W.tail n).offset + j)).source ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
        (W.metricExtension n j t).inner x v w =
          (scaleMetric (W.source.scale ((W.tail n).offset + j))
            (W.source.scale_pos _) (W.source.flow.family.metric
              (W.source.time ((W.tail n).offset + j) +
                t / W.source.scale ((W.tail n).offset + j)))).inner
            (W.commonMaps ((W.tail n).offset + j) x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.commonMaps ((W.tail n).offset + j)) x v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.commonMaps ((W.tail n).offset + j)) x w) := by
  have he := eventually_metric_extensions_eq_actual_pullback
    (W.maps n) ((pointedCanonicalSlab g f hn o n).S.family.metric 0)
    (W.comparisonBumps n) (W.sigmaSource n) (W.targetSigmaCompact n) K hK
  filter_upwards [he] with j hj
  obtain ⟨U, hU, hKU, hUs, hmetric⟩ := hj
  have hUs' := hUs
  change U ⊆ ((W.maps n).partialDiffeomorph j).source at hUs'
  rw [W.common] at hUs'
  refine ⟨U, hU, hKU, hUs', ?_⟩
  have hmap : (W.maps n).map j = (W.commonMaps ((W.tail n).offset + j) : M → N) := by
    exact congrArg (fun D : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞ => (D : M → N))
      (W.common n j)
  intro t x hx v w
  have hh := hmetric t x hx v w
  rw [hmap] at hh
  exact hh

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
