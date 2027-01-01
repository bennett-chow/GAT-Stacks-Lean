import RicciFlow.CheegerNaber2015.CodimensionTwo.Flat.Surface
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicIsometry

/-! Euclidean growth and flatness contradict a finite normalized harmonic radius in (5.7). -/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Connection Geometry.Curvature Integral.Measure HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The last contradiction in Theorem 5.2, applied on the actual limiting
smooth manifold. A complete flat metric of Euclidean volume growth has
infinite harmonic radius at every point. -/
theorem harmonicRadius_eq_top_of_complete_flat_volume_growth (hn : 0 < n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    (hflat : ∀ x (X Y Z : TangentSpace (𝓡 n) x), riemannOp (LeviCivita g) x X Y Z = 0)
    (p : M) {v : ℝ} (hv : 0 < v) (hvol : ∀ R : ℝ, 0 < R → ENNReal.ofReal (v * R ^ n) ≤
      riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p R)) (x : M) :
    harmonicRadius g x = ⊤ := by
  have he : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by omega⟩
  let P (m : ℕ) : Prop := ∃ J : Diffeomorph (𝓡 m) (𝓡 n) (Coordinates m) M ∞,
    Diffeomorph.pullbackMetricCross g J = Geometry.standardEuclideanMetric _
  have hJ : P n := (congrArg P he).mp
    (exists_euclidean_diffeomorph_of_complete_flat_volume_growth g hg hflat p hv
      (by simpa only [he] using hvol))
  obtain ⟨J, hJ⟩ := hJ
  exact harmonicRadius_eq_top_of_euclidean_diffeomorph g J hJ x

end DifferentialGeometry
