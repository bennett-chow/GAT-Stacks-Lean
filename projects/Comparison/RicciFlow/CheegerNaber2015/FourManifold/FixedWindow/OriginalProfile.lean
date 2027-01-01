import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.Propagation
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialRatios

/-! # The original fixed volume-ratio hypothesis of Theorem 8.6 determines all interior masses -/
noncomputable section
open Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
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

/-- The original 1/4-to-4 logarithmic Bishop drop tending to zero forces the Euclidean
fourth-power volume profile throughout the centered four-ball. -/
theorem tendsto_ball_volume_ratio_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-3 * δ i))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (ha₄ : a ≤ 4) (hb : 0 < b) (hb₄ : b ≤ 4) :
    let V := fun i r => (riemannianVolumeMeasure (𝓡 4) (M i) (g i)).real
      (riemannianBallOf (g i) (p i) r)
    Tendsto (fun i => V i b / V i a) atTop (𝓝 ((b / a) ^ 4)) := by
  intro V
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let q i := Real.sqrt (δ i)
  let W i r := V i r / V i 4
  have hq (i : ℕ) : 0 ≤ q i := Real.sqrt_nonneg _
  have hq₀ : Tendsto q atTop (𝓝 0) := by simpa [q] using hδ₀.sqrt
  have hq₂ (i : ℕ) : q i ^ 2 = δ i := Real.sq_sqrt (hδ i)
  have hV (i : ℕ) (r : ℝ) (hr : 0 < r) : 0 < V i r :=
    riemannianBall_volume_real_pos (g i) (hg i) _ hr
  have hmodel := tendsto_hyperbolicRadialVolume_ratio_zero 3 (by norm_num : (0:ℝ) < 4)
    (by norm_num : (0:ℝ) ≤ 1/4) q (Eventually.of_forall hq) hq₀
  have hpin' : Tendsto (fun i => W i (1/4)) atTop (𝓝 ((1/16:ℝ)^4)) := by
    have hexp := (Real.continuous_exp.tendsto 0).comp hpin
    have h := hmodel.mul hexp
    norm_num at h ⊢
    apply h.congr
    intro i
    let A := modelVolume (-(δ i)) 4
    let U := hyperbolicRadialVolume (q i) 3
    have hAU (r : ℝ) : A r = 4 * euclideanUnitBallVolume 4 * U r := by
      dsimp [A, U]
      rw [← hq₂ i, modelVolume_neg_sq _ _ _ (hq i)]
      norm_num
    have hU (r : ℝ) (hr : 0 < r) : 0 < U r := hyperbolicRadialVolume_pos (hq i) hr
    have hA (r : ℝ) (hr : 0 < r) : 0 < A r := by
      rw [hAU]
      positivity [euclideanUnitBallVolume_pos 4, hU r hr]
    simp only [logVolumeRatio, finrank_euclideanSpace_fin]
    change U (1/4) / U 4 * Real.exp
      (-Real.log (V i 4 / A 4) - -Real.log (V i (1/4) / A (1/4))) = W i (1/4)
    rw [show -Real.log (V i 4 / A 4) - -Real.log (V i (1/4) / A (1/4)) =
      Real.log (V i (1/4) / A (1/4)) - Real.log (V i 4 / A 4) by ring,
      Real.exp_sub, Real.exp_log (div_pos (hV i _ (by norm_num)) (hA _ (by norm_num))),
      Real.exp_log (div_pos (hV i _ (by norm_num)) (hA _ (by norm_num)))]
    dsimp only [W]
    rw [hAU, hAU]
    field_simp [(hV i 4 (by norm_num)).ne', (hU 4 (by norm_num)).ne',
      (hU (1/4) (by norm_num)).ne', (euclideanUnitBallVolume_pos 4).ne']
    exact mul_div_cancel_left₀ _ (hU (1 / 4) (by norm_num)).ne'
  have hdef i a (ha' : 0 < a) (ha₁ : a ≤ 1) r R (_ : 0 < r) (hrR : r ≤ R) (_ : R ≤ 4) :
      let C := radialMassFactor (q i) a R
      0 ≤ C * W i (a*r) - W i r ∧ C * W i (a*r) - W i r ≤ C * W i (a*R) - W i R := by
    have hRic' : RicciBoundedBelow (g i) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) :=
      by simpa [hq₂] using hRic i
    have H := radial_volume_deficit_nested (g i) (hg i) (by simp) (p i) (hq i) ha' ha₁ hrR hRic'
    change _ ∧ _ at H
    simp only [finrank_euclideanSpace_fin] at H
    let C := radialMassFactor (q i) a R
    change 0 ≤ C * V i (a*r) - V i r ∧ C * V i (a*r) - V i r ≤ C * V i (a*R) - V i R at H
    simpa only [W, ← mul_div_assoc, ← sub_div] using
      And.intro (div_nonneg H.1 (hV i 4 (by norm_num)).le)
        (div_le_div_of_nonneg_right H.2 (hV i 4 (by norm_num)).le)
  have hh (r : ℝ) (hr : 0 < r) (hr₄ : r ≤ 4) := tendsto_interior_mass_of_fixed_endpoints hq₀
    W (fun i => div_self (hV i _ (by norm_num)).ne') hpin' hdef hr hr₄
  have H := (hh b hb hb₄).div (hh a ha ha₄) (by positivity)
  have he (i : ℕ) : W i b / W i a = V i b / V i a := by
    dsimp [W]
    field_simp [(hV i a ha).ne', (hV i 4 (by norm_num)).ne']
  convert H.congr he using 1
  field_simp

end DifferentialGeometry.FourManifold
