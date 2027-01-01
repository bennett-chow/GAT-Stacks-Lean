import RicciFlow.CheegerNaber2015.CodimensionTwo.FlatLimit
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.Euclidean

/-! Infinite elliptic harmonic radius at the Euclidean end of the rigidity argument. -/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Connection Geometry.Curvature Integral.Measure HarmonicRadius
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem ellipticHarmonicRadius_eq_top_of_euclidean_diffeomorph
    (g : SmoothRiemannianMetric (𝓡 n) M)
    (J : Diffeomorph (𝓡 n) (𝓡 n) (Coordinates n) M ∞)
    (hJ : Diffeomorph.pullbackMetricCross g J = euclideanMetric) (x : M) :
    ellipticHarmonicRadius g (1 / 2) 2 x = ⊤ := by
  have h := ellipticHarmonicRadius_eq_of_isometric_diffeomorph J hJ (1 / 2) 2 (J.symm x)
  rwa [J.apply_symm_apply, ellipticHarmonicRadius_euclidean] at h

variable [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The uniformly elliptic harmonic radius is infinite on a complete flat
manifold with Euclidean lower volume growth at one basepoint. -/
theorem ellipticHarmonicRadius_eq_top_of_complete_flat_volume_growth (hn : 0 < n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    (hflat : ∀ x (X Y Z : TangentSpace (𝓡 n) x), riemannOp (LeviCivita g) x X Y Z = 0)
    (p : M) {v : ℝ} (hv : 0 < v) (hvol : ∀ R : ℝ, 0 < R → ENNReal.ofReal (v * R ^ n) ≤
      riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p R)) (x : M) :
    ellipticHarmonicRadius g (1 / 2) 2 x = ⊤ := by
  have he : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by omega⟩
  let P (m : ℕ) : Prop := ∃ J : Diffeomorph (𝓡 m) (𝓡 n) (Coordinates m) M ∞,
    Diffeomorph.pullbackMetricCross g J = Geometry.standardEuclideanMetric _
  have hJ : P n := (congrArg P he).mp
    (exists_euclidean_diffeomorph_of_complete_flat_volume_growth g hg hflat p hv
      (by simpa only [he] using hvol))
  obtain ⟨J, hJ⟩ := hJ
  exact ellipticHarmonicRadius_eq_top_of_euclidean_diffeomorph g J hJ x

end DifferentialGeometry
