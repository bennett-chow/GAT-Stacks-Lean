import RicciFlow.CheegerNaber2015.FourManifold.FixedWindowModel.Tolerance
import RicciFlow.CheegerNaber2015.FourManifold.NeckTheorem.Scale
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldTangents.PinchedModel

/-! Uniform original marked shell charts at all sufficiently small pinched dyadic radii. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle HarmonicRadius
  Integral.Measure Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers VolumeScales
local notation "V" => Coordinates 4

/-- The cutoff on the dyadic index absorbs the original Ricci bound. The remaining
condition is solely the original logarithmic volume drop at that scale. -/
theorem exists_marked_shells_at_small_pinched_dyadic_radii {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0, 0} V 3), ∀ ε > (0:ℝ),
      ∃ η > (0:ℝ), ∃ A : ℕ, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
        [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
        [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
        (_hg : RiemannianMetricComplete g) (p : M),
        (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
        letI : MeasurableSpace M := borel _
        letI : BorelSpace M := ⟨rfl⟩
        ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ g (riemannianBallOf g p 1) →
        ∀ j ≥ A, logVolumeRatio g 1 p (4*dyadicRadius j) -
          logVolumeRatio g 1 p (dyadicRadius j/4) < η →
          ∃ Q ∈ models, HasMarkedDyadicShell g p j ε Q := by
  let w := v / ((2:ℝ)^4 * hyperbolicRadialVolume 1 3 2)
  have hw : 0 < w := div_pos hv (mul_pos (by norm_num)
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num)))
  obtain ⟨models,_,H⟩ := exists_finite_round_shell_models_of_fixed_window hw
  refine ⟨models,?_⟩
  intro ε hε
  obtain ⟨η,hη,_,Hη⟩ := H (a := 1/4) (u := 3) (by norm_num) (by norm_num) (by norm_num) hε
  have hr : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((hr.pow 2).eventually_lt_const (show (0:ℝ)^2 < η by
    simpa using hη))
  refine ⟨η,hη,A,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel _
  let : BorelSpace M := ⟨rfl⟩
  intro hvol j hj hpin
  let s := dyadicRadius j
  have hs : 0 < s := dyadicRadius_pos _
  have hs₁ : s ≤ 1 := dyadicRadius_antitone (Nat.zero_le _)
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  have hl := ricciBoundedBelow_of_metricRicci_norm_le g 3 hRic
  have hmass : ENNReal.ofReal w ≤ riemannianVolumeMeasure (𝓡 4) _ G (riemannianBallOf G p 1) := by
    simpa only [w,finrank_euclideanSpace_fin,Nat.reduceSub,zero_add] using
      tangent_scale_unit_ball_volume_lower g hg p p (q := 1) (D := 0) zero_le_one le_rfl hv hs hs₁
        (by simpa using hl) (by rw [riemannianEDistOf_self,ENNReal.toReal_zero]) hvol
  have hcur z : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ 3*s^2 := by
    dsimp only [G]; rw [metricRicci_norm_scale,inv_pow,inv_inv,mul_comm 3]
    exact mul_le_mul_of_nonneg_left (hRic z) (sq_nonneg _)
  have he (r : ℝ) : logVolumeRatio G (s^2) p r = logVolumeRatio g 1 p (s*r) := by
    simpa only [mul_one] using logVolumeRatio_blowup g p (by simp) hs zero_le_one r
  have hm := logVolumeRatio_monotoneOn g hg zero_le_one (by simpa using hl) p
  have hr' : s/4 ≤ 4*s := by linarith
  have hdrop : |logVolumeRatio G (s^2) p 4 - logVolumeRatio G (s^2) p (1/4)| ≤ η := by
    rw [he,he,mul_comm s 4,show s*(1/4) = s/4 by ring,abs_of_nonneg]
    · exact hpin.le
    · exact sub_nonneg.mpr (hm (div_pos hs (by norm_num)) (mul_pos (by norm_num) hs) hr')
  obtain ⟨Q,hQ,_,⟨e,he'⟩,_⟩ := Hη M G (hg.scaleMetric _ _) p (s^2) (sq_nonneg _) (hA j hj).le
    hcur hmass hdrop
  exact ⟨Q,hQ,e,he'⟩

end DifferentialGeometry.FourManifold
