import RicciFlow.CheegerNaber2015.EffectiveRegularity.HarmonicTubes
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.CurvatureTheorem

/-! Both original subcritical estimates of Cheeger–Naber Theorem 1.8. -/
noncomputable section
open Set Manifold MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Integral.Measure Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Theorem 1.8 in every positive dimension. Both bounds use one constant chosen
before the manifold. Its Einstein consequence uses the invariant curvature regularity
scale on the original open balls. -/
theorem exists_curvature_moment_and_einstein_tube_bound {n : ℕ} (hn : 0 < n)
    {v q : ℝ} (hv : 0 < v) (hq : 0 < q) (hq2 : q < 2) :
    ∃ K > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (_hg : RiemannianMetricComplete g) (p : M),
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ (n : ℝ) - 1) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let μ := riemannianVolumeMeasure (𝓡 n) M g
      let U := riemannianBallOf g p 1
      v ≤ μ.real U → IntegrableOn (fun x => riemannCurvatureNorm g x ^ q) U μ ∧
        (∫ x in U, riemannCurvatureNorm g x ^ q ∂μ) / μ.real U ≤ K ∧
        ∀ c : ℝ, HasEinsteinConstantOn g univ c → ∀ r : ℝ, 0 < r → r ≤ 1 →
          μ (riemannianTube g r (U ∩ {x | regularityScale g x ≤ r})) ≤
            ENNReal.ofReal K * ENNReal.ofReal (r ^ (2 * q)) := by
  by_cases hn4 : 4 ≤ n
  · let s := (q + 2) / 2
    have hqs : q < s := by dsimp [s]; linarith
    have hs2 : s < 2 := by dsimp [s]; linarith
    obtain ⟨A, hA, HA⟩ := exists_elliptic_harmonic_radius_tube_bound hn4 hv
      (show 0 < 2 * s by linarith) (by linarith : 2 * s < 4)
    obtain ⟨B, hB, HB⟩ := exists_elliptic_harmonic_radius_tube_bound hn4 hv
      (show 0 < 2 * q by linarith) (by linarith : 2 * q < 4)
    obtain ⟨C, hC, HC⟩ := exists_einstein_regularityScale_tube_of_ellipticHarmonicRadius.{0}
      hn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
      (show 0 ≤ 2 * q by linarith) hB.le
    let D := curvatureBoundFromTubes n (1 / 2) 2 s q A v
    refine ⟨max D C, hC.trans_le (le_max_right ..), ?_⟩
    intro M _ _ _ _ _ _ _ g hg p hRic
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    dsimp only
    intro hvol
    have hR (y : M) : Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ ((n - 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using hRic y
    obtain ⟨hi, hm⟩ := average_curvature_of_elliptic_harmonic_radius_tubes (by omega : 2 ≤ n)
      g hg hRic p (by norm_num : (0 : ℝ) < 1 / 2) hq hq2.le hqs hA.le hv hvol (HA M g hg p hR hvol)
    refine ⟨hi, hm.trans (le_max_left ..), fun c hE r hr hr₁ => ?_⟩
    exact (HC g hg p c hE hRic (HB M g hg p hR hvol) r hr hr₁).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right D C)) le_rfl)
  · let D := (126 : ℝ) ^ q
    let C := radiusTwoVolumeUpper n * (12 : ℝ) ^ (2 * q)
    have hD : 0 < D := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨max D C, hD.trans_le (le_max_left ..), ?_⟩
    intro M _ _ _ _ _ _ _ g hg p hRic
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    dsimp only
    intro _
    obtain ⟨hi, hm⟩ := average_curvature_of_dim_le_three hn (by omega) g hg hRic p hq.le
    refine ⟨hi, hm.trans (le_max_left ..), fun _ _ r hr hr₁ => ?_⟩
    exact (volume_regularityScale_tube_of_dim_le_three hn (by omega) g hg hRic p
      (show 0 ≤ 2 * q by linarith) hr hr₁).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right D C)) le_rfl)

end DifferentialGeometry
