/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.KernelMeanCenters
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldQuadraticMoment
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldPhysicalHeights
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalHeatCenterEscape

/-! # The linear potential drift locates every physical orbifold heat center -/
noncomputable section
open Set Filter MeasureTheory Bamler Topology
open scoped ENNReal NNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G}

/-- A two-sided height estimate for every actual center and every nearby physical point.
Neither the center nor the terminal pole is required to lie in the regular set. -/
theorem CylindricalModel.abs_height_sub_drift_le (S : CylindricalModel g f)
    (he : IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A)
      (fun _ => driftedHeatOperator g f))
    {E : ℝ} (hE : 0 < E) (heq : ∀ x, g.scalar x + g.energy f x = E)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X) {H : ℝ≥0}
    (z : G.Slice (pastSliceTime t s))
    (hz : G.IsHCenter H (pastSliceTime t s) t s.property.le (e t q) z) (y : X) :
    let τ := (t : ℝ) - s
    |f y - (f q + E*τ)| ≤ Real.sqrt E *
      (dist (e (pastSliceTime t s) y) z + Real.sqrt ((H:ℝ)*τ)) := by
  let B : ℝ≥0 := ⟨Real.sqrt E,Real.sqrt_nonneg _⟩
  let a := pastSliceTime t s
  have hg (x : X) : g.energy f x ≤ (B:ℝ)^2 := by
    rw [show (B:ℝ)^2 = E from Real.sq_sqrt hE.le,← heq x]
    exact le_add_of_nonneg_left (S.scalar_nonneg x)
  have hlip : LipschitzWith B (f ∘ (e a).symm) := by
    intro x y
    have h := f.edist_le_mul_length (B := B) (Real.sqrt_pos.mpr hE) hg ((e a).symm x) ((e a).symm y)
    rw [← he.distance a,(e a).apply_symm_apply,(e a).apply_symm_apply] at h
    exact h
  obtain ⟨hi,hm,_,_⟩ := S.potential_mean_and_variance he heq t s q
  exact abs_height_sub_mean_le_at_heat_center e f f.continuous t s q hlip hi hm z hz y

/-- Heat centers and their parabolic neighborhoods escape every compact subset
as the backward duration tends to infinity, for arbitrary moving poles with
heights eventually bounded below. The Ricci-flat alternative is excluded here. -/
theorem CylindricalModel.tendsto_cocompact_of_heat_center_balls (S : CylindricalModel g f)
    (hnf : ¬ ∀ p (z : (A.chart p).Domain), metricRicciAt (g.lift p) z = 0)
    (he : IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A)
      (fun _ => driftedHeatOperator g f))
    {ι : Type*} {l : Filter ι} (t : ι → Iio (0 : ℝ)) (s : ∀ i, Iio (t i : ℝ))
    (q y : ι → X) (hq : ∃ m : ℝ, ∀ᶠ i in l, m ≤ f (q i))
    (ht : Tendsto (fun i => (t i : ℝ) - s i) l atTop)
    {H : ℝ≥0} (z : ∀ i, G.Slice (pastSliceTime (t i) (s i)))
    (hz : ∀ᶠ i in l, G.IsHCenter H (pastSliceTime (t i) (s i)) (t i) (s i).property.le
      (e (t i) (q i)) (z i)) (D : ℝ)
    (hy : ∀ᶠ i in l, dist (e (pastSliceTime (t i) (s i)) (y i)) (z i) ≤
      D * Real.sqrt ((t i : ℝ) - s i)) : Tendsto y l (cocompact X) := by
  let : ConnectedSpace X := S.connected
  obtain ⟨E,hE⟩ := constant_hamilton_energy S.steady
  obtain ⟨q₀⟩ := (inferInstance : Nonempty X)
  have hE0 : 0 < E := by
    rw [← hE q₀]
    exact add_pos_of_pos_of_nonneg ((S.positive_scalar_or_ricciFlat.resolve_right hnf) q₀)
      (metric_inner_self_nonneg (g.lift q₀) _ _)
  apply tendsto_cocompact_of_parabolic_height_bound f.continuous (V := D + Real.sqrt H)
    (Real.sqrt_pos.mpr hE0) ht hq
  filter_upwards [hz,hy] with i hi hd
  let τ := (t i : ℝ) - s i
  have hτ : 0 < τ := sub_pos.mpr (s i).property
  have h := (abs_le.mp (S.abs_height_sub_drift_le he hE0 hE _ _ _ _ hi (y i))).1
  rw [Real.sqrt_mul H.coe_nonneg] at h
  change - (Real.sqrt E * (dist _ _ + Real.sqrt H * Real.sqrt τ)) ≤ f (y i) - (f (q i) + E*τ) at h
  rw [Real.sq_sqrt hE0.le]
  change _ + E/2 * τ - _ - _ < _
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith only [h,mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg E),mul_pos hE0 hτ,hlog]

end BryantOrbifold
