/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientChartUniformLocalRadiusPhase
import RicciFlow.VolumeDichotomy.ClosedCharacteristicLocalPhaseIsometry
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetimeMaps
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetimeCoverage
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeCharacteristic

/-! # The original radius phase in the same supplied covered metric -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The native 28/r² budget transfers through the actual prescribed chart
embedding. The supplied original radius and time-product metric are retained;
there is no replacement atlas, subsequence, metric or radius. -/
theorem original_uniform_local_radius_phase
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let S := P.originalOpenPairs none
    let n := Module.finrank ℝ E
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let hC := (P.original_strict_past_setting full conc).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
    ∀ (ρ : S.flow.SpaceTime → ℝ≥0∞) (G : SmoothRiemannianMetric J X),
      (∀ j (y : (K j).lim.Carrier) t, ρ ((K j).lim.toSpaceTime (y,t)) =
        P.originalAncientChartRadius σ (K j) t y) →
      CoveredSpacetime.HasTimeProductMetric G →
      let R (x : X) := ρ (CoveredRegularSpacetime.nativePoint x).val
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x : X,
        ∃ B : Set X, IsOpen B ∧ x ∈ B ∧
          ∀ δ : ℝ, 0 < δ → ∃ u : X → ℝ,
            ContMDiffOn J 𝓘(ℝ) ∞ u B ∧
            (∀ y ∈ B, |u y - characteristicRadiusPhase r (R y)| ≤ δ) ∧
            ∀ y ∈ B, ∀ v : TangentSpace J y,
              |mvfderiv J u y v| ≤ (28/r^2)*Real.sqrt (G.inner y v v) := by
  intro S n A X J hC
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
  intro ρ G identify product R r hr x
  obtain ⟨_,⟨j,rfl⟩,hn,p,rfl⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime x
  let φ := (K j).lim
  let : Nonempty
      (φ.toRegularPartChart.interiorTimeDomain × φ.toRegularPartChart.Carrier) := ⟨p⟩
  let Φ := φ.coveredRegularPartialDiffeomorph hC (mem_range_self j : φ ∈ A) hn
  let g := φ.toRegularPartChart.characteristicProductMetric 1 (by norm_num)
  let nativeRadius (q : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier) :=
    P.originalAncientChartRadius σ (K j) q.1 q.2
  have pull : ∀ q ∈ Φ.source, ∀ v : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) q,
      G.inner (Φ q) (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J Φ q v)
        (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J Φ q v) = g.inner q v v := by
    intro q _ v
    have met := product φ.toRegularPartChart (mem_image_of_mem _ (mem_range_self j : φ ∈ A))
      hn q v v
    change G.inner (Φ q) (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J Φ q v)
      (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J Φ q v) = _ at met
    rw [SpacetimeChart.characteristicProductMetric_inner]
    simpa only [one_mul] using met
  have same : ∀ q ∈ Φ.source, R (Φ q) = nativeRadius q := by
    intro q _
    change ρ (CoveredRegularSpacetime.nativePoint
      (φ.toCoveredRegularSpacetime (mem_range_self j : φ ∈ A) hn q)).val = _
    rw [RegularChart.nativePoint_toCoveredRegularSpacetime]
    exact identify j q.2 _
  apply local_radius_phase_approximation_of_partial_isometry Φ g G nativeRadius R r (28/r^2)
    pull same
    (fun q _ => P.original_chart_uniform_local_radius_phase hdim full conc σ mono (K j) r hr q)
  change φ.toCoveredRegularSpacetime (mem_range_self j : φ ∈ A) hn p ∈ Φ.target
  have target : Φ.target = range (φ.toCoveredRegularSpacetime
      (mem_range_self j : φ ∈ A) hn) :=
    RegularChart.coveredRegularPartialDiffeomorph_target hC φ (mem_range_self j : φ ∈ A) hn
  rw [target]
  exact mem_range_self p
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
