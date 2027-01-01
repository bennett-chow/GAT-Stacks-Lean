/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrbifoldBalls
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrbifoldOverlap

/-!
# Connected sweeps of heat-center balls

Both smooth and isolated-orbifold intrinsic open balls are path connected.
Consequently, the concentration balls in the proof of BCDMZ Proposition 3.8
have connected union on every interval of scales. This conclusion precedes
the geometric assertion that these balls lie in smooth necks.
-/

noncomputable section
open Filter Set MeasureTheory Manifold Bamler Metric TopologicalSpace DifferentialGeometry
open BryantBlueprint BryantBlueprint.SphericalEnd
open scoped Topology ContDiff Manifold ENNReal

universe u
variable {K : Type*} [TopologicalSpace K] [ConnectedSpace K] {G : MetricFlow.{u} (Iio (0 : ℝ))}

namespace BryantBlueprint.SphericalEnd

/-- The union of intrinsic heat-center balls on a smooth soliton is connected
for any continuous family of backward times and any choice of centers. -/
theorem isConnected_iUnion_centerBallIn
    {E D M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace D] {I : ModelWithCorners ℝ E D} [TopologicalSpace M] [ChartedSpace D M]
    [IsManifold I ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    {e : SliceCoordinates M G} {L : (M → ℝ) → M → ℝ} {g : SmoothRiemannianMetric I M}
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g)
      (ContMDiff I 𝓘(ℝ) ∞) (fun _ => L))
    (t : Iio (0 : ℝ)) (x : M) {H : NNReal} (hH : 0 < H)
    (τ : K → Iio (t : ℝ)) (hτ : Continuous τ) (z : ∀ i, G.Slice (pastSliceTime t (τ i)))
    (hz : ∀ i, G.IsHCenter H (pastSliceTime t (τ i)) t (τ i).property.le (e t x) (z i)) :
    IsConnected (⋃ i, centerBallIn e H t (τ i) (z i)) := by
  let : MetrizableSpace M := (e t).isEmbedding.metrizableSpace
  apply isConnected_iUnion_centerBallIn_of_continuous e t x hH τ hτ z hz
    (continuous_backwardProbabilityIn he t x)
  intro i
  rw [centerBallIn_eq he]
  exact (isPathConnected_riemannianBallOf g _ (Real.sqrt_pos.mpr
    (mul_pos (by norm_num) (mul_pos hH (sub_pos.mpr (τ i).property))))).isConnected

end BryantBlueprint.SphericalEnd

namespace BryantOrbifold

/-- The connected-union conclusion also holds in the given orbifold length
metric, even when a heat center or its concentration ball meets singular points. -/
theorem isConnected_iUnion_centerBallIn
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Atlas X} {e : SliceCoordinates X G} {L : (X → ℝ) → X → ℝ} {g : RiemannianMetric A}
    (he : IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A) (fun _ => L))
    (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (t : Iio (0 : ℝ)) (x : X) {H : NNReal} (hH : 0 < H)
    (τ : K → Iio (t : ℝ)) (hτ : Continuous τ) (z : ∀ i, G.Slice (pastSliceTime t (τ i)))
    (hz : ∀ i, G.IsHCenter H (pastSliceTime t (τ i)) t (τ i).property.le (e t x) (z i)) :
    IsConnected (⋃ i, centerBallIn e H t (τ i) (z i)) := by
  apply isConnected_iUnion_centerBallIn_of_continuous e t x hH τ hτ z hz
    (continuous_backwardProbabilityIn he t x)
  intro i
  rw [centerBallIn_eq he]
  simp only [← hd, edist_lt_ofReal]
  let p := (e (pastSliceTime t (τ i))).symm (z i)
  let r := Real.sqrt (64 * ((H : ℝ) * ((t : ℝ) - τ i)))
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos (by norm_num) (mul_pos hH (sub_pos.mpr (τ i).2)))
  have eqball : {y | dist p y < r} = ball p r := by ext y; simp [dist_comm]
  change IsConnected {y | dist p y < r}
  rw [eqball]
  exact (g.isPathConnected_ball hd p hr).isConnected

end BryantOrbifold
