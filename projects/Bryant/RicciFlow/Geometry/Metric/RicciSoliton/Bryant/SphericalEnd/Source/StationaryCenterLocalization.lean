/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenterModelInput
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.StationaryOverlap

/-!
# Applying center localization to actual stationary heat centers

Write a backward time as the terminal time minus the lag, keeping the lag at
least one to define parameters on the whole real line. The spatial blow-down
length factor is its inverse square root. Bamler's heat-center variance balls
then have a fixed multiple of the reciprocal of this length factor as radius.
-/

open Set Filter Manifold Metric Bamler MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry BryantLaw
noncomputable section
namespace BryantBlueprint.SphericalEnd

/-- Earlier time associated with a backward lag, kept below the pole at every parameter. -/
def centerBackwardTime (t : Iio (0 : ℝ)) (u : ℝ) : Iio (t : ℝ) :=
  ⟨(t : ℝ) - max 1 u,mem_Iio.mpr (sub_lt_self _ (zero_lt_one.trans_le (le_max_left 1 u)))⟩

/-- Parabolic spatial length factor at the chosen backward time. -/
def centerBackwardScale (u : ℝ) : ℝ := (Real.sqrt (max 1 u))⁻¹

theorem continuous_centerBackwardTime (t : Iio (0 : ℝ)) : Continuous (centerBackwardTime t) :=
  continuous_induced_rng.mpr ((continuous_const (y := (t : ℝ))).sub
    ((continuous_const (y := (1 : ℝ))).max continuous_id))

theorem continuous_centerBackwardScale : Continuous centerBackwardScale :=
  (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).inv₀ fun u =>
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_left 1 u))).ne'

universe u
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M]
  [IsManifold 𝓘(ℝ, Cart) ∞ M] [T3Space M] [MeasurableSpace M] [BorelSpace M]
  {G : MetricFlow.{u} (Iio (0 : ℝ))} {e : SliceCoordinates M G}
  {L : (M → ℝ) → M → ℝ} {g : SmoothRiemannianMetric 𝓘(ℝ, Cart) M}

/-- Position of the chosen actual earlier-slice center in physical stationary coordinates. -/
def physicalBackwardCenter (e : SliceCoordinates M G) (t : Iio (0 : ℝ))
    (z : ∀ s, G.Slice (pastSliceTime t s)) (u : ℝ) : M :=
  (e (pastSliceTime t (centerBackwardTime t u))).symm (z (centerBackwardTime t u))

/-- The actual stationary H-center balls overlap at every lag with a universal
multiple of the reciprocal length scale. This holds for any choice of H-centers
before taking any sequence or tangent flow. -/
theorem physical_backward_center_overlap
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g)
      (ContMDiff 𝓘(ℝ, Cart) 𝓘(ℝ) ∞) (fun _ => L))
    (t : Iio (0 : ℝ)) (x : M) {H : NNReal} (hH : 0 < H)
    (z : ∀ s, G.Slice (pastSliceTime t s))
    (hz : ∀ s, G.IsHCenter H (pastSliceTime t s) t s.property.le (e t x) (z s))
    (i : ℝ) : ∀ᶠ j in 𝓝 i,
    (riemannianBallOf g (physicalBackwardCenter e t z i)
        (Real.sqrt (64 * (H : ℝ)) / centerBackwardScale i) ∩
      riemannianBallOf g (physicalBackwardCenter e t z j)
        (Real.sqrt (64 * (H : ℝ)) / centerBackwardScale j)).Nonempty := by
  let a := Real.sqrt (64*(H:ℝ))
  have hball (v : ℝ) : centerBallIn e H t (centerBackwardTime t v) (z (centerBackwardTime t v)) =
      riemannianBallOf g (physicalBackwardCenter e t z v) (a / centerBackwardScale v) := by
    rw [centerBallIn_eq he]
    have hr : Real.sqrt (64*((H:ℝ) * ((t:ℝ) - (centerBackwardTime t v:ℝ)))) =
        a / centerBackwardScale v := by
      dsimp [centerBackwardTime,centerBackwardScale,a]
      rw [show (t:ℝ) - ((t:ℝ) - max 1 v) = max 1 v by ring, ← mul_assoc,
        Real.sqrt_mul (by positivity),div_inv_eq_mul]
    exact congrArg (fun r => {y | riemannianEDistOf g (physicalBackwardCenter e t z v) y <
      ENNReal.ofReal r}) hr
  filter_upwards [(continuous_centerBackwardTime t).continuousAt.tendsto.eventually
    (eventually_inter_centerBallIn he t x hH z hz (centerBackwardTime t i))] with j hj
  simpa only [hball] using hj

/-- In a stationary smooth presentation, the overlap needed to localize the spherical
end follows from the kernel and its actual H-centers. The sole geometric premise here is
ordinary marked smooth cylinder convergence at those centers along diverging lags. -/
def overlapping_of_stationary_heat_center_limits
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g)
      (ContMDiff 𝓘(ℝ, Cart) 𝓘(ℝ) ∞) (fun _ => L))
    (t : Iio (0 : ℝ)) (x : M) {H : NNReal} (hH : 0 < H)
    (z : ∀ s, G.Slice (pastSliceTime t s))
    (hz : ∀ s, G.IsHCenter H (pastSliceTime t s) t s.property.le (e t x) (z s))
    {k : ℝ}
    (hmarked : MarkedCenterLimits g (physicalBackwardCenter e t z) centerBackwardScale k) :
    OverlappingMarkedCenterLimits g where
  center := physicalBackwardCenter e t z
  scale := centerBackwardScale
  linkScale := k
  convergence := hmarked
  continuous_scale := continuous_centerBackwardScale
  overlap := ⟨_,.of_forall (physical_backward_center_overlap he t x hH z hz)⟩

end BryantBlueprint.SphericalEnd
