/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.CenterOverlap
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.TestConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat
import RicciFlow.Bamler.MetricFlow.Centers

/-!
# Nearby heat-center balls overlap in stationary coordinates

In the smooth case the continuity and overlap follow from the heat equation
in a stationary presentation and the defining bound of the chosen centers.
No estimate for the speed or continuity of the centers is used. This proves
the overlap claim in the proof of BCDMZ, arXiv:2102.04649v2, Proposition 3.8,
with balls of radius eight times the square root of the variance bound.
-/

noncomputable section

open Filter Set MeasureTheory Manifold Bamler Metric TopologicalSpace
open scoped Topology ContDiff Manifold ENNReal

namespace BryantBlueprint.SphericalEnd

universe u

variable {G : MetricFlow.{u} (Iio (0 : ℝ))}

/-- The earlier time expressed in the ambient ancient interval. -/
abbrev pastSliceTime (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) : Iio (0 : ℝ) :=
  ⟨s, (mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩

/-- The concentration ball on the slice at time `s`, expressed in the common coordinates. -/
def centerBallIn {X : Type*} [TopologicalSpace X] (e : SliceCoordinates X G)
    (H : NNReal) (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (z : G.Slice (pastSliceTime t s)) :
    Set X :=
  (e (pastSliceTime t s)) ⁻¹' ball z (Real.sqrt (64 * ((H : ℝ) * ((t : ℝ) - s))))

/-- Strict majority of the fixed-coordinate backward probability in the ball
of an actual heat center at an earlier slice. -/
theorem half_lt_backwardProbabilityIn_centerBall
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : SliceCoordinates X G) (t : Iio (0 : ℝ)) (x : X) {H : NNReal} (hH : 0 < H)
    (r : Iio (t : ℝ)) (z : G.Slice (pastSliceTime t r))
    (hz : G.IsHCenter H (pastSliceTime t r) t r.property.le (e t x) z) :
    1 / 2 < (backwardProbabilityIn e t x r : Measure X) (centerBallIn e H t r z) := by
  let a := pastSliceTime t r
  let B := ball z (Real.sqrt (64 * ((H : ℝ) * ((t : ℝ) - r))))
  change (1 / 2 : ℝ≥0∞) < ((G.kernel a t r.property.le (e t x)).map (e a).symm)
    ((e a) ⁻¹' B)
  rw [Measure.map_apply (e a).symm.continuous.measurable
    (isOpen_ball.preimage (e a).continuous).measurableSet]
  have hB : (e a).symm ⁻¹' ((e a) ⁻¹' B) = B := by
    ext y
    simp only [mem_preimage, Homeomorph.apply_symm_apply]
  rw [hB]
  exact half_lt_measure_centerBall _ _ (mul_pos hH (sub_pos.mpr r.property)) hz

/-- Given weak continuity, arbitrary choices of heat centers at nearby times
give overlapping open balls on the common spatial manifold. -/
theorem eventually_inter_centerBallIn_of_continuousAt
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    (e : SliceCoordinates X G) (t : Iio (0 : ℝ)) (x : X) {H : NNReal} (hH : 0 < H)
    (z : ∀ s, G.Slice (pastSliceTime t s))
    (hz : ∀ s, G.IsHCenter H (pastSliceTime t s) t s.property.le (e t x) (z s))
    (s : Iio (t : ℝ)) (hμ : ContinuousAt (backwardProbabilityIn e t x) s) :
    ∀ᶠ r in 𝓝 s, (centerBallIn e H t s (z s) ∩ centerBallIn e H t r (z r)).Nonempty := by
  exact eventually_inter_nonempty_of_half_lt hμ
    (fun r => isOpen_ball.preimage (e (pastSliceTime t r)).continuous)
    (fun r => half_lt_backwardProbabilityIn_centerBall e t x hH r (z r) (hz r))

/-- In common coordinates the ball of a slice center uses the actual distance
at that slice. The center on the spatial manifold is the inverse image of the slice point. -/
theorem centerBallIn_eq {X : Type*} [TopologicalSpace X] {e : SliceCoordinates X G}
    {d : Iio (0 : ℝ) → X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : ℝ → (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e d sm L) (H : NNReal) (t : Iio (0 : ℝ)) (s : Iio (t : ℝ))
    (z : G.Slice (pastSliceTime t s)) :
    centerBallIn e H t s z = {y | d (pastSliceTime t s) ((e (pastSliceTime t s)).symm z) y <
      ENNReal.ofReal (Real.sqrt (64 * ((H : ℝ) * ((t : ℝ) - s))))} := by
  ext y
  change dist (e _ y) z < _ ↔ d _ _ y < _
  rw [dist_comm, ← edist_lt_ofReal, ← he.distance, Homeomorph.apply_symm_apply]

/-- Connectedness for center balls over any continuously parametrized set of earlier times.
This allows restricting the sweep to arbitrarily small blow-down scales. -/
theorem isConnected_iUnion_centerBallIn_of_continuous
    {X K : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace K] [ConnectedSpace K] (e : SliceCoordinates X G)
    (t : Iio (0 : ℝ)) (x : X) {H : NNReal} (hH : 0 < H) (τ : K → Iio (t : ℝ)) (hτ : Continuous τ)
    (z : ∀ i, G.Slice (pastSliceTime t (τ i)))
    (hz : ∀ i, G.IsHCenter H (pastSliceTime t (τ i)) t (τ i).property.le (e t x) (z i))
    (hμ : Continuous (backwardProbabilityIn e t x))
    (hB : ∀ i, IsConnected (centerBallIn e H t (τ i) (z i))) :
    IsConnected (⋃ i, centerBallIn e H t (τ i) (z i)) := by
  apply isConnected_iUnion_of_eventually_inter hB
  intro k
  exact eventually_inter_nonempty_of_half_lt ((hμ.comp hτ).continuousAt (x := k))
    (fun i => isOpen_ball.preimage (e (pastSliceTime t (τ i))).continuous)
    (fun i => half_lt_backwardProbabilityIn_centerBall e t x hH (τ i) (z i) (hz i))

section Smooth

variable {E D M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace D] {I : ModelWithCorners ℝ E D} [TopologicalSpace M] [ChartedSpace D M]
  [IsManifold I ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {e : SliceCoordinates M G} {d : Iio (0 : ℝ) → M → M → ℝ≥0∞} {L : (M → ℝ) → M → ℝ}

/-- Backward probabilities from a fixed pole are narrowly continuous in
stationary coordinates on a smooth manifold. -/
theorem continuous_backwardProbabilityIn
    (he : IsGeometricPresentation e d (ContMDiff I 𝓘(ℝ) ∞) (fun _ => L))
    (t : Iio (0 : ℝ)) (x : M) : Continuous (backwardProbabilityIn e t x) := by
  let : SecondCountableTopology M := (e t).isEmbedding.secondCountableTopology
  let : MetrizableSpace M := (e t).isEmbedding.metrizableSpace
  let : LocallyCompactSpace D := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace D M
  apply continuous_iff_continuousAt.mpr
  intro s
  exact tendsto_probabilityMeasure_of_contMDiff_tests I fun φ hφ hK hnn =>
    (he.continuous_integral_backwardProbabilityIn t x hφ hK hnn hφ.continuous).continuousAt

/-- Local overlap of the actual heat-center balls of a smooth stationary presentation. -/
theorem eventually_inter_centerBallIn
    (he : IsGeometricPresentation e d (ContMDiff I 𝓘(ℝ) ∞) (fun _ => L))
    (t : Iio (0 : ℝ)) (x : M) {H : NNReal} (hH : 0 < H)
    (z : ∀ s, G.Slice (pastSliceTime t s))
    (hz : ∀ s, G.IsHCenter H (pastSliceTime t s) t s.property.le (e t x) (z s))
    (s : Iio (t : ℝ)) :
    ∀ᶠ r in 𝓝 s, (centerBallIn e H t s (z s) ∩ centerBallIn e H t r (z r)).Nonempty := by
  let : MetrizableSpace M := (e t).isEmbedding.metrizableSpace
  exact eventually_inter_centerBallIn_of_continuousAt e t x hH z hz s
    (continuous_backwardProbabilityIn he t x).continuousAt

end Smooth
end BryantBlueprint.SphericalEnd
