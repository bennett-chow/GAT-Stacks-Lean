import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.HarmonicTube
import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.Tube
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.LowDimension

/-! # Remark 1.11 for the curvature regularity scale -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle
  HarmonicRadius RegularityScale
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The original curvature regularity scale satisfies (1.10) under a bound on the
first covariant derivative of Ricci. The constant is chosen before the manifold. -/
theorem exists_regularityScale_tube_bound_of_nablaRic {n : ℕ} (hn : 0 < n)
    {v s : ℝ} (hv : 0 < v) (hs : 0 < s) (hs4 : s < 4) (D : ℝ) :
    ∃ C > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (_hg : RiemannianMetricComplete g) (p : M),
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ (n : ℝ) - 1) →
      (∀ y, Real.sqrt (normSq0S g y 3 (metricNablaRic g y)) ≤ D) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let μ := riemannianVolumeMeasure (𝓡 n) M g
      let U := riemannianBallOf g p 1
      v ≤ μ.real U → ∀ r : ℝ, 0 < r → r ≤ 1 →
        μ (riemannianTube g r (U ∩ {x | regularityScale g x ≤ r})) ≤
          ENNReal.ofReal C * ENNReal.ofReal (r ^ s) := by
  by_cases hn4 : 4 ≤ n
  · obtain ⟨A, hA, HA⟩ := exists_elliptic_harmonic_radius_tube_bound hn4 hv hs hs4
    obtain ⟨C, hC, HC⟩ := exists_ricciJet_regularityScale_tube_of_ellipticHarmonicRadius.{0}
      hn D (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) hs.le hA.le
    refine ⟨C, hC, ?_⟩
    intro M _ _ _ _ _ _ _ g hg p hRic hD
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    dsimp only
    intro hvol
    have hR (y : M) : Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ ((n - 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using hRic y
    exact HC g hg p ⟨fun y _ => hRic y, fun y _ => hD y⟩ (HA M g hg p hR hvol)
  · let C := radiusTwoVolumeUpper n * (12 : ℝ) ^ s
    refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), ?_⟩
    intro M _ _ _ _ _ _ _ g hg p hRic _
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    dsimp only
    intro _ r hr hr1
    exact (volume_regularityScale_tube_of_dim_le_three hn (by omega) g hg hRic p hs.le hr hr1).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right 1 C)) le_rfl)

end DifferentialGeometry
