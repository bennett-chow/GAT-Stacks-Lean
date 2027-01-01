import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.OriginalRays
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.ShiftedBallComparison

/-! # Interior source points lie arbitrarily close to long minimizing radial segments -/
noncomputable section
open Set Manifold MeasureTheory Filter Metric
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- For every fixed radial fraction, every source ball with sufficient buffer inside the
contracted four-ball meets that fraction of a minimizing segment from the original basepoint. -/
theorem eventually_exists_nearby_radial_segment_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-3 * δ i))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {a ρ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hρ : 0 < ρ) (hρ₈ : ρ ≤ 8) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
      Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ᶠ i in atTop, ∀ x : M i, dist x (p i) + ρ ≤ a * 4 →
      ∃ y ∈ ball (p i) 4, ∃ z ∈ ball x ρ, dist (p i) z = a * dist (p i) y ∧
        dist z y = (1 - a) * dist (p i) y := by
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let μ i := riemannianVolumeMeasure (𝓡 4) (M i) (g i)
  let V i r := (μ i).real (ball (p i) r)
  let q i := Real.sqrt (δ i)
  have hq i : 0 ≤ q i := Real.sqrt_nonneg _
  have hq₀ : Tendsto q atTop (𝓝 0) := by simpa [q] using hδ₀.sqrt
  have hB (i : ℕ) (x : M i) (r : ℝ) : riemannianBallOf (g i) x r = ball x r := by
    ext z
    change edist x z < ENNReal.ofReal r ↔ dist z x < r
    rw [edist_lt_ofReal,dist_comm]
  have hRic' i : RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) := by
    simpa [q, Real.sq_sqrt (hδ i)] using hRic i
  have hVr i : 0 < V i 4 := by
    simpa only [V, μ, hB] using riemannianBall_volume_real_pos (g i) (hg i) (p i)
      (by norm_num : (0:ℝ) < 4)
  let K i := radialMassFactor (q i) a 4
  have hK := tendsto_radialMassFactor hq₀ a 4
  have hrat := tendsto_ball_volume_ratio_of_fixed_window M g hg p hδ hδ₀ hRic hpin
    (by norm_num : (0:ℝ)<4) le_rfl (by positivity : 0<a*4) (by linarith : a*4≤4)
  have hrat' : Tendsto (fun i => V i (a*4) / V i 4) atTop (𝓝 (a^4)) := by
    simpa only [V, μ, hB, mul_div_cancel_right₀ a (by norm_num : (4:ℝ) ≠ 0)] using hrat
  have hD : Tendsto (fun i => K i * (V i (a*4) / V i 4) - 1) atTop (𝓝 0) := by
    simpa only [K, inv_pow, inv_mul_cancel₀ (pow_ne_zero 4 ha.ne'), sub_self] using
      (hK.mul hrat').sub_const 1
  let J := (8/ρ)^4 + 1
  have hJ : 0 < J := by dsimp [J]; positivity
  let A i := hyperbolicRadialVolume (q i) 3
  have hcmp := tendsto_hyperbolicRadialVolume_ratio_zero 3 hρ (by norm_num : (0:ℝ) ≤ 8) q
    (.of_forall hq) hq₀
  filter_upwards [hcmp.eventually_le_const (show (8/ρ)^4 < J by dsimp [J]; linarith),
    hD.eventually_lt_const (inv_pos.mpr hJ)] with i hi hdef x hx
  let : IsFiniteMeasureOnCompacts (μ i) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
  have hx₄ : x ∈ riemannianClosedBallOf (g i) (p i) 4 := by
    change edist (p i) x ≤ ENNReal.ofReal 4
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 4),dist_comm]
    linarith
  have hshift := riemannianBall_volume_le_shifted_hyperbolic_ratio (g i) (hg i) (p i) (hq i)
    (by norm_num : (0:ℝ) < 4) le_rfl hρ (by linarith : ρ ≤ 2*4)
    (ricciBoundedBelowOn_of_global (hRic' i)) hx₄
  have hA₄ : 0 < A i 4 := hyperbolicRadialVolume_pos (hq i) (by norm_num)
  have hA₈ : 0 < A i 8 := hyperbolicRadialVolume_pos (hq i) (by norm_num)
  have hAρ : 0 < A i ρ := hyperbolicRadialVolume_pos (hq i) hρ
  simp only [finrank_euclideanSpace_fin] at hshift
  change μ i (riemannianBallOf (g i) (p i) 4) ≤ ENNReal.ofReal
    ((A i 4 / A i 4) * (A i (2*4) / A i ρ)) * μ i (riemannianBallOf (g i) x ρ) at hshift
  rw [div_self hA₄.ne',one_mul,hB,hB,show (2:ℝ)*4=8 by norm_num] at hshift
  have hs := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top) hshift
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hA₈.le hAρ.le)] at hs
  have hlow : V i 4 ≤ J * (μ i).real (ball x ρ) :=
    hs.trans (mul_le_mul_of_nonneg_right hi measureReal_nonneg)
  have hmin : 1 ≤ K i := by
    dsimp [K,radialMassFactor]
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_pow₀ ((one_le_inv₀ ha).mpr ha₁)
    · exact Real.one_le_exp (by positivity [hq i])
  obtain ⟨P, hP, hm, hp⟩ := exists_original_minimizing_contraction (g i) (hg i) (by simp) (p i)
    (hq i) ha ha₁ (hRic' i)
  have hsub : ball x ρ ⊆ ball (p i) (a*4) := by
    intro z hz
    exact (dist_triangle _ x _).trans_lt (by linarith [mem_ball.mp hz])
  have hb := measureReal_preimage_ge_of_contraction (μ i) (S := ball (p i) 4)
    (T := ball (p i) (a*4)) (V := ball x ρ) isOpen_ball.measurableSet isOpen_ball.measurableSet
    hsub measure_ball_ne_top measure_ball_ne_top hm (zero_le_one.trans hmin) (by
      intro e hme
      have h := hp 4 e hme
      norm_num [hB, K, radialMassFactor, μ] at h ⊢
      exact h)
  have hcost : K i * V i (a*4) - V i 4 < (μ i).real (ball x ρ) := by
    have h₁ : (K i * V i (a*4) - V i 4) / V i 4 < J⁻¹ := by
      rwa [sub_div, div_self (hVr i).ne', mul_div_assoc]
    have h₂ := (div_lt_iff₀ (hVr i)).mp h₁
    exact h₂.trans_le ((inv_mul_le_iff₀ hJ).mpr hlow)
  have hpos : 0 < (μ i).real (ball (p i) 4 ∩ P ⁻¹' ball x ρ) := by
    change V i 4 - K i * (V i (a*4) - (μ i).real (ball x ρ)) ≤ _ at hb
    linarith [mul_le_mul_of_nonneg_right hmin (measureReal_nonneg (μ := μ i) (s := ball x ρ))]
  obtain ⟨y,hy,hy'⟩ := MeasureTheory.nonempty_of_measure_ne_zero
    (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  refine ⟨y, hy, P y, hy', ?_⟩
  exact hP y

end DifferentialGeometry.FourManifold
