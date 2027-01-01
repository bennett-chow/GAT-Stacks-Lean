import RicciFlow.CheegerNaber2015.EffectiveRegularity.SymmetricScales
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.StratifiedTube
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.RescaledTube

/-! Uniform subcritical bounds for tubes of the original harmonic-radius sublevel sets. -/
noncomputable section
open Set Manifold MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- For every exponent below four, tubes of the actual ellipticity-normalized harmonic
radius satisfy the Cheeger–Naber bound. Only the dimension, exponent and unit-volume lower
bound enter the constant. This also bounds the larger printed harmonic radius. -/
theorem exists_elliptic_harmonic_radius_tube_bound {n : ℕ} (hn : 4 ≤ n)
    {v s : ℝ} (hv : 0 < v) (hs : 0 < s) (hs4 : s < 4) :
    ∃ B > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (_hg : RiemannianMetricComplete g) (p : M),
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ ((n - 1 : ℕ) : ℝ)) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g (riemannianTube g r
        (riemannianBallOf g p 1 ∩ {x | ellipticHarmonicRadius g (1 / 2) 2 x ≤ ENNReal.ofReal r})) ≤
        ENNReal.ofReal B * ENNReal.ofReal (r ^ s) := by
  obtain ⟨ε, hε, a, ha, hreg⟩ := exists_harmonic_radius_factor_at_symmetric_scales hn hv
  obtain ⟨D, hD, hQ⟩ := exists_quantitative_stratum_tube_bound.{0} (by omega : 0 < n) hv hε
    (show 0 < 4 - s by linarith)
  let V := radiusTwoVolumeUpper n
  let C := max D V * (2 : ℝ) ^ s
  have hC : 0 < C := mul_pos (hD.trans_le (le_max_left ..)) (Real.rpow_pos_of_pos (by norm_num) _)
  let B := max C V * a ^ s
  have hB : 0 < B := mul_pos (hC.trans_le (le_max_left ..))
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le ha) _)
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvB r hr hr1
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let U := riemannianBallOf g p 1
  let ρ := ellipticHarmonicRadius g (1 / 2) 2
  let ρ' (x : M) := ENNReal.ofReal a * ρ x
  have hRic' := ricciBoundedBelow_of_metricRicci_norm_le g _ hRic
  have hV : ENNReal.ofReal v ≤ μ U := by
    apply (ENNReal.ofReal_le_ofReal hvB).trans
    exact ENNReal.ofReal_toReal_le
  have hpow : 2 * (s / 2) = s := by ring
  have hunit : μ (riemannianTube g 1 U) ≤ ENNReal.ofReal V := by
    apply volume_unitTube_unitBall_le (by omega) g hg p
    intro y
    simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using hRic y
  have hsub (x : M) : RegularityScale.cappedInteriorRadius ρ' a x ≤ ρ x := by
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le ha)).ne'
      ENNReal.ofReal_ne_top).mpr
    exact (min_le_right _ _).trans_eq (mul_comm _ _)
  have hT (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      μ (riemannianTube g t (U ∩ {x | ρ' x ≤ ENNReal.ofReal t})) ≤
        ENNReal.ofReal C * ENNReal.ofReal (t ^ s) := by
    have hstr := hQ (n - 4) M g hg hRic' p hvB
    rw [← hpow] at hstr
    have H := volume_radius_tube_of_codimension_four_stratification g hg p (fun _ _ => rfl) n
      finrank_euclideanSpace_fin hn hRic' (half_pos hs) hstr ρ' (hreg M g hg p hRic hV) ht ht1
    simpa only [hpow, C, V] using H
  have H := RegularityScale.tube_bound_cappedInteriorRadius g μ U ρ' ha hs.le
    (ENNReal.ofReal C) (ENNReal.ofReal V) hunit hT hr hr1
  apply (measure_mono ?_).trans (H.trans_eq ?_)
  · rintro y ⟨x, ⟨hx, hρ⟩, hy⟩
    exact ⟨x, ⟨hx, (hsub x).trans hρ⟩, hy⟩
  · rw [← ENNReal.ofReal_max, ← ENNReal.ofReal_mul (hC.le.trans (le_max_left ..))]

end DifferentialGeometry
