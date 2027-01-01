/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.VolumeScales.Counting
import RicciFlow.CheegerNaber2015.VolumeScales.GeometryBound

/-!
# Finitely many bad volume scales in dimension four

Cheeger--Naber, Annals 182 (2015), Definition 8.13, Lemma 8.15 and
Corollary 8.21. Extended cardinality records both finiteness and its bound.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.VolumeScales

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Geometry.Riemannian.BonnetMyers Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The bad scales of Definition 8.13, expressed as the set of indices whose
bit in the paper's tuple is one. Equality with the tolerance is included. -/
def badVolumeScales (g : SmoothRiemannianMetric I M) (δ : ℝ) (x : M) : Set ℕ :=
  {a | δ ≤ |logVolumeRatio g δ x (4 * dyadicRadius a) -
    logVolumeRatio g δ x (dyadicRadius a / 4)|}

/-- Lemma 8.15 with a uniform bound depending only on noncollapse and the
adjacent-scale tolerance. The local curvature parameter lies in [0,1]. -/
theorem encard_adjacent_logVolumeRatio_drops (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 4)
    {v δ ε : ℝ} (hv : 0 < v) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hε : 0 < ε)
    (hRic : RicciBoundedBelow g (-3 * δ)) (p : M)
    (hnc : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
    {x : M} (hx : x ∈ riemannianBallOf g p 2) :
    {a : ℕ | ε < |logVolumeRatio g δ x (dyadicRadius (a + 1)) -
      logVolumeRatio g δ x (dyadicRadius a)|}.encard ≤
        (⌊Real.log (euclideanUnitBallVolume 4 * 3 ^ 4 * Real.exp 9 / v) / ε⌋₊ : ℕ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hRic' : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)) := by
    simpa [hn] using hRic
  apply encard_adjacent_dyadic_drops_le _ (logVolumeRatio_monotoneOn g hg hδ hRic' x)
    (fun _ hr => logVolumeRatio_nonneg g hg hδ hRic' x hr) _ hε
  simpa only [Real.sqrt_one, one_mul] using logVolumeRatio_one_le g hg hn hδ hδ₁ hv hRic p hnc hx

/-- Corollary 8.21 for the threshold-inclusive bad-scale set. The count
depends only on noncollapse and the common curvature and pinching parameter. -/
theorem encard_badVolumeScales_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 4)
    {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (hRic : RicciBoundedBelow g (-3 * δ)) (p : M)
    (hnc : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
    {x : M} (hx : x ∈ riemannianBallOf g p 2) :
    (badVolumeScales g δ x).encard ≤
      ((2 + ⌊4 * Real.log (euclideanUnitBallVolume 4 * 3 ^ 4 *
        Real.exp (Real.sqrt δ * 9) / v) / δ⌋₊ : ℕ) : ℕ∞) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hRic' : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)) := by
    simpa [hn] using hRic
  exact encard_dyadic_bad_scales_le _ (logVolumeRatio_monotoneOn g hg hδ.le hRic' x)
    (fun _ hr => logVolumeRatio_nonneg g hg hδ.le hRic' x hr)
    (logVolumeRatio_one_le g hg hn hδ.le le_rfl hv hRic p hnc hx) hδ

end DifferentialGeometry.VolumeScales
