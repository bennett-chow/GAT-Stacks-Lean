/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.Stable
import RicciFlow.CheegerNaber2015.FourManifold.ALE.BlowdownObservation
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.ConeChartLimit
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedUniqueness

/-! The unique pointed cone at infinity of the original complete Ricci-flat four-manifold. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "AVR" => PDE.RicciFlow.Perelman.KappaSolutions.asymptoticVolumeRatio
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Every sequence of original radii tending to infinity converges to the same Euclidean
orbit space. Each prescribed proper pointed blowdown is based isometric to this cone and
its deck order is the reciprocal of the asymptotic volume ratio. -/
theorem exists_unique_marked_blowdown (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (hflat : ∀ x, metricRicciAt g x = 0)
    (hV : 0 < AVR g p) : ∃ Q : RoundSphereQuotient.{0, 0} V 3,
      (AVR g p).toReal = (Nat.card Q.Γ : ℝ)⁻¹ ∧
      letI := roundObservationMetric g
      letI := deckFintype Q
      ∀ (s : ℕ → ℝ) (hs : ∀ i, 0 < s i), Tendsto s atTop atTop →
        TendstoPointedGromovHausdorff
          (fun i => RescaledSpace ⟨(s i)⁻¹, inv_pos.mpr (hs i)⟩ M)
          (fun _ => p) (orbitProjection Q.ρ.range 0) ∧
        ∀ (Y : Type*) [MetricSpace Y] [ProperSpace Y] (y : Y),
          TendstoPointedGromovHausdorff (fun i => RescaledSpace ⟨(s i)⁻¹, inv_pos.mpr (hs i)⟩ M)
            (fun _ => p) y →
              ∃ f : Y ≃ᵢ euclideanOrbitSpace Q.ρ.range, f y = orbitProjection _ 0 := by
  obtain ⟨Q,hQ,H⟩ := exists_stable_round_model_at_infinity g hg p hflat hV
  refine ⟨Q,hQ,?_⟩
  let := roundObservationMetric g
  let := deckFintype Q
  let := properSpace_euclideanOrbitSpace Q.ρ.range
  intro s hs htop
  have ht : TendstoPointedGromovHausdorff (fun i => RescaledSpace ⟨(s i)⁻¹,inv_pos.mpr (hs i)⟩ M)
      (fun _ => p) (orbitProjection Q.ρ.range 0) := by
    intro R hR ε hε
    have hobs := large_ball_observations_of_two_ball_markings (hg := hg) (p := p) (Q := Q)
      (fun d hd => (H (a := 1) (b := 2) zero_lt_one (by norm_num) (by norm_num) hd).mono
        (fun t ht htpos => (ht htpos).1)) hR.le hε
    filter_upwards [htop.eventually hobs] with i hi
    exact (hi (hs i)).some.exists_pointed_openBall_map hR
  exact ⟨ht,fun Y _ _ y hy => hy.exists_isometryEquiv ht⟩

end DifferentialGeometry.FourManifold
