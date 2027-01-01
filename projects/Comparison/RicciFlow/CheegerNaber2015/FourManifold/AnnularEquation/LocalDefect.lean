import RicciFlow.CheegerNaber2015.FourManifold.AnnularEquation.Energy
import RicciFlow.CheegerNaber2015.FourManifold.AnnularEquation.SmoothTest

/-! # The limiting local distributional equation for squared distance from the original center -/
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

/-- On any compactly buffered inner ball, the original radial Laplacian comparison becomes
equality on every uniformly bounded sequence of signed compact smooth tests, with no bounds
on their derivatives. The right-hand side tends to the Euclidean value eight. -/
theorem tendsto_radial_laplacian_error_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-3 * δ i))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0)) {R : ℝ} (hR : 0 < R) (hR₄ : R ≤ 4)
    {r K : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hK : 0 ≤ K)
    (P : ∀ i, compactlySupportedSmoothFunctions (𝓡 4) (M i))
    (hS : ∀ i, tsupport ((P i).val : M i → ℝ) ⊆ riemannianBallOf (g i) (p i) r)
    (hB : ∀ i x, |(P i).val x| ≤ K) :
    let μ := fun i => riemannianVolumeMeasure (𝓡 4) (M i) (g i)
    let χ := fun i => quadraticBallCutoff (g i) (p i) R
    let c := fun i => 8 + 6 * Real.sqrt (δ i) * R
    Tendsto (fun i => c i * (∫ x, (P i).val x ∂μ i) +
      ∫ x, χ i x * laplacian (LeviCivita (g i)) (g i) (P i).val x ∂μ i) atTop (𝓝 0) := by
  intro μ χ c
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let U i := riemannianBallOf (g i) (p i) R
  let V i := (μ i).real (U i)
  have hv i : 0 < V i := riemannianBall_volume_real_pos (g i) (hg i) (p i) hR
  let A := K / (R^2-r^2)
  have hgap : 0 < R^2-r^2 := by nlinarith [sq_nonneg (R-r),mul_pos (sub_pos.mpr hrR) hR]
  have hE : 0 ≤ A := div_nonneg hK hgap.le
  have hbound i x : |(P i).val x| ≤ A * χ i x := by
    by_cases hx : x ∈ tsupport ((P i).val : M i → ℝ)
    · have hxr := ENNReal.toReal_lt_of_lt_ofReal (hS i hx)
      change (riemannianEDistOf (g i) (p i) x).toReal < r at hxr
      have hval : R^2-r^2 ≤ χ i x := by
        dsimp only [χ,quadraticBallCutoff,cappedSquaredDistance]
        rw [min_eq_right (hxr.trans hrR).le]
        exact sub_le_sub_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hxr.le 2) _
      calc
        _ ≤ K := hB i x
        _ = A * (R^2-r^2) := (div_mul_cancel₀ _ hgap.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hval hE
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact mul_nonneg hE ((quadraticBallCutoff_properties (g i) (hg i) (p i) hR).1 x)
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
  have hupper : Tendsto (fun i => (A * modelVolume (-1) 4 R) * |D i/V i|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using hlim.abs.const_mul (A * modelVolume (-1) 4 R)
  apply squeeze_zero_norm' _ hupper
  filter_upwards [hC] with i hi
  have hRi : RicciBoundedBelow (g i) (-(((Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) - 1 : ℕ) :
      ℝ) * (Real.sqrt (δ i))^2)) := by simpa [Real.sq_sqrt (hδ i)] using hRic i
  have hH := abs_radial_smooth_test_le_tent_defect (g i) (hg i) (p i) (Real.sqrt_nonneg _)
    hR hRi (z i) (hz i) (hrep i) (P i) ((hS i).trans (riemannianBallOf_mono _ _ hrR.le)) A
    (hbound i)
  norm_num only [finrank_euclideanSpace_fin,Nat.reduceSub,Nat.cast_ofNat, Nat.ofNat_pos,
    Nat.reduceMul, Nat.reduceAdd] at hH
  change |c i * (∫ x, (P i).val x ∂μ i) + ∫ x, χ i x *
    laplacian (LeviCivita (g i)) (g i) (P i).val x ∂μ i| ≤ A * D i at hH
  rw [Real.norm_eq_abs]
  apply hH.trans
  calc
    _ ≤ A * |D i| := mul_le_mul_of_nonneg_left (le_abs_self _) hE
    _ = (A * V i) * |D i / V i| := by
      rw [abs_div, abs_of_pos (hv i)]
      field_simp [(hv i).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hE) (abs_nonneg _)

end DifferentialGeometry.FourManifold
