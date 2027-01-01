/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.Recovery
import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.Sequence

/-! # Exclusion of the uniformly regular Euclidean blowup with unit harmonic radius -/

noncomputable section
open Set Metric Manifold Filter
open scoped NNReal ENNReal ContDiff Manifold Topology
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers

variable {n : ℕ} {M : ℕ → Type*} [∀ s, TopologicalSpace (M s)]
    [∀ s, ChartedSpace (Coordinates n) (M s)] [∀ s, IsManifold (𝓡 n) ∞ (M s)]
    [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)] [∀ s, ConnectedSpace (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {p : ∀ s, M s}

theorem IsEuclideanUnitHarmonicRadiusLimit.eventually_hasEllipticChart_two (hn : 2 ≤ n)
    (H : IsEuclideanUnitHarmonicRadiusLimit g p)
    (hchart : HasUniformEllipticHarmonicChartsOnBall g p 6) :
    ∀ᶠ s in atTop, HasEllipticChart (g s) (1 / 2) 2 (p s) 2 := by
  let : ∀ s, T2Space (TangentBundle (𝓡 n) (M s)) := fun _ => inferInstance
  obtain ⟨κ, hκ, hR⟩ := H.ricciLower
  obtain ⟨η, hη, hN⟩ := H.localRicci 6
  obtain ⟨r, hr, hr1, hC⟩ := hchart
  exact eventually_hasEllipticChart_of_euclideanPointedLimit hn H.complete hκ hR
    (by filter_upwards [hN, hη.eventually_lt_const zero_lt_one] with s hs h1 x hx
        exact (hs x hx).trans h1.le)
    hr hr1 (hC.mono fun s hs x hx => hs x (riemannianBallOf_mono _ _ (by norm_num) hx)) H.pointed

theorem IsEuclideanUnitHarmonicRadiusLimit.false_of_uniformCharts (hn : 2 ≤ n)
    (H : IsEuclideanUnitHarmonicRadiusLimit g p)
    (hchart : HasUniformEllipticHarmonicChartsOnBall g p 6) :
    False := by
  obtain ⟨s, hs⟩ := (H.eventually_hasEllipticChart_two hn hchart).exists
  have hb := hs.le_radius
  rw [H.radius] at hb
  norm_num at hb

end DifferentialGeometry
