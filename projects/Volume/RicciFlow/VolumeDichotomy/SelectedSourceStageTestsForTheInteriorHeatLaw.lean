/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRowGeometryAtMassiveCenters
import RicciFlow.VolumeDichotomy.CalibratedDiagonalForAllClosedHeatCenters

/-! # Joint tests on the closed interiors with the original terminal-law chart exhaustion -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N]
  {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D]
  [IsManifold (𝓡 4) ∞ D] [T2Space D] [SigmaCompactSpace D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩

/-- The chart comparison tests the old terminal law, while centers are selected
with the interior law. A fixed physical transfer radius and a fixed physical
core radius suffice. The lower coefficient loses only the universal dimension-four
factor and the explicit source growth factor, uniformly in the length scale. -/
theorem eventually_interior_heat_center_bounds_from_physical_source
    (g : SmoothRiemannianMetric (𝓡 4) D) (p : D)
    (compact : ∀ a, IsCompact (riemannianClosedBallOf g p a))
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (old based : ℕ → Measure N)
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (old i)) (m : Set D → ℝ)
    {β A B c ε κ : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 1 ≤ c) (hε : 0 < ε) (hκ : 0 < κ)
    (core : 1 - β / 2 < m (riemannianClosedBallOf g p (c * A)))
    (σ : ℕ → ℕ) (exhaust : ∀ K : Set D, IsCompact K →
      ∃ f : RegularSliceComparison g p G old m, K ⊆ f.domain ∧ ∃ o, f.seq = fun i => σ (i+o))
    (transfer : ∀ᶠ i in atTop, ∀ z, β ≤ (based (σ i)).real (riemannianClosedBallOf (G (σ i)) z 3) →
      β / 2 ≤ (old (σ i)).real (riemannianClosedBallOf (G (σ i)) z (c*B)))
    (ric : ∀ x, ∀ v : TangentSpace (𝓡 4) x, 0 ≤ ricciTensor g x v v)
    (vol : ∀ y, riemannianEDistOf g y p ≤ ENNReal.ofReal ((8*(A+B+1))*c) →
      ∀ t, 0 < t → t ≤ c → ENNReal.ofReal (κ * t^4) ≤
        riemannianVolumeMeasure (𝓡 4) D g (riemannianBallOf g y t)) :
    ∀ᶠ i in atTop, ClosedHeatCenterBoundsAtScale (G (σ i)) (based (σ i))
      β ε (κ / (4 * 3^4)) c := by
  have hpos : 0 < c := zero_lt_one.trans_le hc
  have both := eventually_closed_ricci_and_volume_at_every_massive_center g p compact G old
    prob m (mul_pos hpos hA) core σ exhaust (r := c*B) (L := 0) (mul_pos hpos hB)
    le_rfl hpos hε ric (κ := κ) (by
      intro y hy t ht cap
      apply vol y _ t ht cap
      rw [riemannianEDistOf_comm]
      exact hy.trans (ENNReal.ofReal_le_ofReal (by nlinarith)))
  filter_upwards [both, transfer] with i tests heat
  intro z hz
  have keep := tests z (heat z hz)
  refine ⟨keep.1 z ?_,?_⟩
  · change riemannianEDistOf _ z z ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  · intro r hr cap
    have lower := keep.2 (r/3) (by positivity) (by linarith)
    rw [show 3*(r/3) = r by ring] at lower
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) N (G (σ i))
    let U := riemannianBallOf (G (σ i)) z r
    have finite := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (G (σ i))
    have ne : (4 : ℝ≥0∞) * μ U ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ U)
    have real := ENNReal.toReal_mono ne lower
    rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul] at real
    change κ / (4 * 3^4) * r^4 ≤ μ.real U
    rw [show κ / (4 * 3^4) * r^4 = (κ*(r/3)^4)/4 by ring]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    simpa only [ENNReal.toReal_ofNat,Measure.real,mul_comm (μ U).toReal (4 : ℝ)] using real

end RicciFlow.VolumeDichotomy
