import RicciFlow.CheegerNaber2015.FourManifold.AnnularEquation.Energy
import RicciFlow.CheegerNaber2015.FourManifold.RadialEikonal.WeightedDefect

/-! Vanishing of the fourth-moment radial residual under the fixed-window hypotheses. -/
noncomputable section
open Set Manifold MeasureTheory Filter Metric
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Operator Geometry.Connection Integral.Measure Integral.L2
  Analysis.Parabolic.TensorSpectral
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- On each fixed original ball of radius at most four, the unnormalized deficit of the
quadratic distance tent tends to zero. -/
theorem exists_tent_with_vanishing_total_defect
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-3 * δ i))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0)) {R : ℝ} (hR : 0 < R) (hR₄ : R ≤ 4) :
    let μ := fun i => riemannianVolumeMeasure (𝓡 4) (M i) (g i)
    let χ := fun i => quadraticBallCutoff (g i) (p i) R
    let c := fun i => 8 + 6 * Real.sqrt (δ i) * R
    ∃ z : ∀ i, TensorH1Compl (g i) 0 0,
      (∀ i, z i ∈ scalarH10 (g i) (riemannianBallOf (g i) (p i) R)) ∧
      (∀ i, (tensorH1ScalarLpNoncompact (g i) (z i) : M i → ℝ) =ᵐ[μ i] χ i) ∧
      Tendsto (fun i => c i * (∫ y, χ i y ∂μ i) - ‖tensorCovGradL2Compl (g i) 0 0 (z i)‖^2)
        atTop (𝓝 0) := by
  intro μ χ c
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let U i := riemannianBallOf (g i) (p i) R
  let V i := (μ i).real (U i)
  have hv i : 0 < V i := riemannianBall_volume_real_pos (g i) (hg i) (p i) hR
  obtain ⟨z,hz,hrep,hlim⟩ := exists_tent_with_vanishing_energy_defect M g hg p hδ hδ₀ hRic
    hpin hR hR₄
  let D i := c i * (∫ y, χ i y ∂μ i) - ‖tensorCovGradL2Compl (g i) 0 0 (z i)‖ ^ 2
  change Tendsto (fun i => D i / V i) atTop (𝓝 0) at hlim
  have hC : ∀ᶠ i in atTop, V i ≤ modelVolume (-1) 4 R := by
    filter_upwards [hδ₀.eventually_lt_const zero_lt_one] with i hi
    have hl : RicciBoundedBelow (g i) (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) - 1 : ℕ) :
        ℝ) * (-1)) := by
      have h := hRic i
      intro y v
      have h₀ := metric_inner_self_nonneg (g i) y v
      calc
        _ ≤ (-3 * δ i) * (g i).inner y v v := mul_le_mul_of_nonneg_right (by simp; linarith) h₀
        _ ≤ _ := h y v
    have hh := (riemannianBallOf_volume_model_comparison (g i) (hg i) (-1) hl (p i)
      hR le_rfl (by norm_num)).2
    have hp : 0 < modelVolume (-1) 4 R := modelVolume_pos (by decide) hR ⟨hR.le, by norm_num⟩
    simpa only [V,μ,U,finrank_euclideanSpace_fin,Measure.real,ENNReal.toReal_ofReal hp.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  refine ⟨z,hz,hrep,?_⟩
  have hl := hlim.abs.const_mul (modelVolume (-1) 4 R)
  rw [abs_zero,mul_zero] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [hC] with i hi
  rw [Real.norm_eq_abs]
  change |D i| ≤ _
  calc
    _ = V i * |D i / V i| := by
      rw [abs_div,abs_of_pos (hv i)]
      field_simp [(hv i).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (abs_nonneg _)

/-- A bounded family of signed moving compact smooth tests gives the fourth-moment
identity in the limit, even when the original radial distance meets its cut locus. -/
theorem tendsto_radial_fourth_moment_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-3 * δ i))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0)) {R : ℝ} (hR : 0 < R) (hR₄ : R ≤ 4)
    {K : ℝ} (P : ∀ i, compactlySupportedSmoothFunctions (𝓡 4) (M i))
    (hS : ∀ i, tsupport ((P i).val : M i → ℝ) ⊆ riemannianBallOf (g i) (p i) R)
    (hB : ∀ i x, |(P i).val x| ≤ K) :
    let μ := fun i => riemannianVolumeMeasure (𝓡 4) (M i) (g i)
    let χ := fun i => quadraticBallCutoff (g i) (p i) R
    let c := fun i => 8 + 6 * Real.sqrt (δ i) * R
    Tendsto (fun i => (∫ x, ((c i+4)*χ i x-4*R^2)*(P i).val x ∂μ i) +
      (∫ x, χ i x ^ 2 * laplacian (LeviCivita (g i)) (g i) (P i).val x ∂μ i) / 2)
      atTop (𝓝 0) := by
  intro μ χ c
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  obtain ⟨z,hz,hrep,hlim⟩ := exists_tent_with_vanishing_total_defect M g hg p hδ hδ₀ hRic
    hpin hR hR₄
  have hu := hlim.const_mul K
  rw [mul_zero] at hu
  apply squeeze_zero_norm' _ hu
  apply Eventually.of_forall
  intro i
  have hRi : RicciBoundedBelow (g i) (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
      (Real.sqrt (δ i))^2)) := by simpa [Real.sq_sqrt (hδ i)] using hRic i
  have h := abs_radial_fourth_moment_le_tent_defect (g i) (hg i) (p i) (Real.sqrt_nonneg _)
    hR hRi (z i) (hz i) (hrep i) (P i) (hS i) K (hB i)
  norm_num only [finrank_euclideanSpace_fin,Nat.reduceSub,Nat.cast_ofNat,Nat.ofNat_pos,
    Nat.reduceMul,Nat.reduceAdd] at h
  exact h

end DifferentialGeometry.FourManifold
