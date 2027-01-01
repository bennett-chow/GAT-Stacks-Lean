/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.GeometricModel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.StationaryOverlap
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrbifoldCutoff

/-!
# Heat-center overlap in the isolated-orbifold case

Compact cutoffs smooth on every orbifold lift detect weak convergence of the
fixed-coordinate backward kernel, including when the pole is a singular point.
-/

noncomputable section
open Filter Set MeasureTheory Bamler BryantBlueprint BryantBlueprint.SphericalEnd
open scoped Topology ENNReal

namespace BryantOrbifold

universe u
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {A : Atlas X} {G : MetricFlow.{u} (Iio (0 : ℝ))} {e : SliceCoordinates X G}
  {d : Iio (0 : ℝ) → X → X → ℝ≥0∞} {L : (X → ℝ) → X → ℝ}

/-- Every pole of a stationary orbifold presentation gives a narrowly
continuous backward kernel in the common spatial coordinates. -/
theorem continuous_backwardProbabilityIn
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => L))
    (t : Iio (0 : ℝ)) (x : X) : Continuous (backwardProbabilityIn e t x) := by
  let : SecondCountableTopology X := (e t).isEmbedding.secondCountableTopology
  let : WeaklyLocallyCompactSpace X := ⟨fun p => by
    obtain ⟨φ, _, hone, hK, _⟩ := A.exists_smooth_bump isOpen_univ (mem_univ p)
    refine ⟨tsupport φ, hK, ?_⟩
    filter_upwards [hone] with y hy
    exact subset_closure (Function.mem_support.mpr (hy.trans_ne one_ne_zero))⟩
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_probabilityMeasure_of_compact_cutoffs (test := SmoothOnLifts A)
  · intro K U hK hU hKU
    obtain ⟨φ, hcomp, hone, hsup, h01⟩ := A.exists_smooth_cutoff hK hU hKU
    exact ⟨φ, φ.smooth_lift, φ.continuous, hcomp, hone, subset_closure.trans hsup, h01⟩
  · intro φ hφ hK hnn
    have hc := A.continuous_of_charts φ (fun p => (hφ p).continuous)
    exact (he.continuous_integral_backwardProbabilityIn t x hφ hK hnn hc).continuousAt

/-- Nearby concentration balls overlap for arbitrary choices of actual orbifold
heat centers, with radius eight times the square root of the variance bound. -/
theorem eventually_inter_centerBallIn
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => L))
    (t : Iio (0 : ℝ)) (x : X) {H : NNReal} (hH : 0 < H)
    (z : ∀ s, G.Slice (pastSliceTime t s))
    (hz : ∀ s, G.IsHCenter H (pastSliceTime t s) t s.property.le (e t x) (z s))
    (s : Iio (t : ℝ)) :
    ∀ᶠ r in 𝓝 s, (centerBallIn e H t s (z s) ∩ centerBallIn e H t r (z r)).Nonempty :=
  eventually_inter_centerBallIn_of_continuousAt e t x hH z hz s
    (continuous_backwardProbabilityIn he t x).continuousAt

end BryantOrbifold
