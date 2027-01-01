/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetric
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeCharacteristicProduct
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetimeCoverage

/-! # An actual smooth physical characteristic on the specified regular locus -/
noncomputable section
open Set Manifold RicciFlow.Geometry DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal
namespace Bamler.MetricFlow.CoveredRegularSpacetime
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I} {A : Set F.RegularChart} {n : ℕ} {H : ℝ≥0}

set_option backward.isDefEq.respectTransparency false in
/-- Actual concentration and interval topology construct the metric and smooth
physical characteristic. No metric, unit-clock or prescribed-field premise is
supplied. The field is defined on this covered open locus, without a
completeness claim. -/
theorem exists_smooth_physical_characteristic (hH : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) :
    letI := isManifold_of_isHConcentrated (F := F) (A := A) (n := n) hH
    ∀ (f : CoveredRegularSpacetime F A n → ℝ)
      (_hf : ContMDiff (coveredSpacetimeModel n) (𝓘(ℝ)) ∞ f),
      ∃ (G : SmoothRiemannianMetric (coveredSpacetimeModel n)
          (CoveredRegularSpacetime F A n))
        (V : ∀ z : CoveredRegularSpacetime F A n, TangentSpace (coveredSpacetimeModel n) z),
        CoveredSpacetime.HasTimeProductMetric G ∧
        ContMDiff (coveredSpacetimeModel n)
          ((coveredSpacetimeModel n).prod 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n))) ∞
          (fun z => (⟨z, V z⟩ : TangentBundle (coveredSpacetimeModel n)
            (CoveredRegularSpacetime F A n))) ∧
        (∀ z, mvfderiv (coveredSpacetimeModel n) CoveredSpacetime.clock z (V z) = 1) ∧
        ∀ (φ : F.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
          (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
          V (φ.toCoveredRegularSpacetime hφ hn p) =
          mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
            (φ.toCoveredRegularSpacetime hφ hn) p
            (1, -gradientFun (φ.metric (p.1 : ℝ))
              (fun y => f (φ.toCoveredRegularSpacetime hφ hn (p.1, y))) p.2) := by
  let := isManifold_of_isHConcentrated (F := F) (A := A) (n := n) hH
  have := secondCountableTopology_regularPart_of_ordConnected (F := F) hI hIn
  intro f hf
  have hc : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ χ ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible χ := by
    rintro _ ⟨ψ, _, rfl⟩ _ ⟨χ, _, rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      hH.transitionsTimeIndependent χ
  have metric := CoveredSpacetime.exists_characteristicProductMetric
    (A := RegularChart.toRegularPartChart '' A) (n := n) hc 1 zero_lt_one
  obtain ⟨G, hG⟩ := metric
  have hG' : CoveredSpacetime.HasTimeProductMetric G := by
    intro φ hφ hn p v w
    simpa only [one_mul] using hG φ hφ hn p v w
  refine ⟨G, CoveredSpacetime.characteristic G f, hG',
    CoveredSpacetime.contMDiff_characteristic hc G hf,
    (fun z => CoveredSpacetime.characteristic_clock_derivative hc G hG' f z), ?_⟩
  intro φ hφ hn p
  exact SpacetimeChart.clockGradientSuspension_eq_spatial_pushforward hc G hG'
    φ.toRegularPartChart (mem_image_of_mem _ hφ) hn hf p
end Bamler.MetricFlow.CoveredRegularSpacetime
