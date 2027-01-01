import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldNecks.SourceModels
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldNecks.Pinching

/-! Uniformly good original dyadic shell charts across arbitrarily many inward scales. -/
noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle HarmonicRadius
  Integral.Measure Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers VolumeScales
local notation "V" => Coordinates 4
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- Choose one original subsequence, then the desired precision and the beginning of a
single dyadic interval. On an eventual tail, all the original marked shell charts in any
specified finite initial segment exist at once. -/
theorem exists_original_inward_shell_chains {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0, 0} V 3),
    ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
      [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
      [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
      [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
      (_hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i),
      (∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ 3) →
      letI : ∀ i, MeasurableSpace (M i) := fun _ => borel _
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
        (riemannianBallOf (g i) (o i) 1)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε > (0:ℝ), ∀ A : ℕ, ∃ α ≥ A, ∀ N : ℕ,
        ∀ᶠ k in atTop, ∀ i : Fin (N+1), ∃ Q ∈ models,
          HasMarkedDyadicShell (g (σ k)) (o (σ k)) (α+i) ε Q := by
  obtain ⟨models,H⟩ := exists_marked_shells_at_small_pinched_dyadic_radii hv
  refine ⟨models,?_⟩
  intro M _ _ _ _ _ _ _ g hg o hRic
  let : ∀ i, MeasurableSpace (M i) := fun _ => borel _
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol
  let P i := logVolumeRatio (g i) 1 (o i)
  have hR i := ricciBoundedBelow_of_metricRicci_norm_le (g i) 3 (hRic i)
  have hm i : MonotoneOn (P i) (Ioi 0) := logVolumeRatio_monotoneOn _ (hg i) zero_le_one
    (by simpa using hR i) _
  have hb (i : ℕ) (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) : P i s ∈
      Icc 0 (Real.log ((euclideanUnitBallVolume 4 * 3^4 * Real.exp (Real.sqrt 1*9)) / v)) := by
    refine ⟨logVolumeRatio_nonneg _ (hg i) zero_le_one (by simpa using hR i) _ hs,
      (hm i hs (show (0:ℝ) < 1 from zero_lt_one) hs₁).trans ?_⟩
    have hf := (riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) zero_lt_one).2
    have hnc := ENNReal.toReal_mono hf (hvol i)
    rw [ENNReal.toReal_ofReal hv.le] at hnc
    exact logVolumeRatio_one_le _ (hg i) (by simp) zero_le_one le_rfl hv (by simpa using hR i)
      (o i) hnc (by norm_num [riemannianBallOf,riemannianEDistOf_self])
  obtain ⟨σ,hσ,hpin⟩ := exists_subsequence_of_long_pinched_dyadic_windows P hm hb
  refine ⟨σ,hσ,?_⟩
  intro ε hε A
  obtain ⟨η,hη,B,hB⟩ := H ε hε
  obtain ⟨α,hα,hα'⟩ := hpin η hη (max A B)
  refine ⟨α,(le_max_left ..).trans hα,?_⟩
  intro N
  filter_upwards [hα' N] with k hk
  intro i
  apply hB (M (σ k)) (g _) (hg _) (o _) (hRic _) (hvol _) (α+i) (by omega)
  have hu : dyadicRadius (α+i) ≤ dyadicRadius α := dyadicRadius_antitone (Nat.le_add_right ..)
  have hl : dyadicRadius (α+N) ≤ dyadicRadius (α+i) := dyadicRadius_antitone (by omega)
  refine (sub_le_sub (hm (σ k) (mul_pos (by norm_num) (dyadicRadius_pos _))
    (mul_pos (by norm_num) (dyadicRadius_pos _)) (mul_le_mul_of_nonneg_left hu (by norm_num)))
    (hm (σ k) (div_pos (dyadicRadius_pos _) (by norm_num))
      (div_pos (dyadicRadius_pos _) (by norm_num))
        (div_le_div_of_nonneg_right hl (by norm_num)))).trans_lt hk

end DifferentialGeometry.FourManifold
