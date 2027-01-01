import RicciFlow.CheegerNaber2015.FourManifold.AnnularEquation.Tent

/-! # Vanishing of the original squared-distance comparison defect on each fixed ball -/
noncomputable section
open Set Manifold MeasureTheory Filter Metric
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Integral.L2 Analysis.Parabolic.TensorSpectral
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- Along the fixed-window sequence, the nonnegative integrated Laplacian comparison defect
against the tent on B_R vanishes, normalized by its true volume. -/
theorem exists_tent_with_vanishing_energy_defect
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-3 * δ i))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0)) {R : ℝ} (hR : 0 < R) (hR₄ : R ≤ 4) :
    let μ := fun i => riemannianVolumeMeasure (𝓡 4) (M i) (g i)
    let U := fun i => riemannianBallOf (g i) (p i) R
    let χ := fun i => quadraticBallCutoff (g i) (p i) R
    let c := fun i => 8 + 6 * Real.sqrt (δ i) * R
    ∃ z : ∀ i, TensorH1Compl (g i) 0 0, (∀ i, z i ∈ scalarH10 (g i) (U i)) ∧
      (∀ i, (tensorH1ScalarLpNoncompact (g i) (z i) : M i → ℝ) =ᵐ[μ i] χ i) ∧
      Tendsto (fun i => (c i * (∫ y, χ i y ∂μ i) - ‖tensorCovGradL2Compl (g i) 0 0 (z i)‖ ^ 2) /
        (μ i).real (U i)) atTop (𝓝 0) := by
  intro μ U χ c
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  choose z hz hrep hE using fun i => exists_scalarH10_quadraticBallCutoff_energy (g i) (hg i)
    (p i) hR
  refine ⟨z,hz,hrep,?_⟩
  have hA := tendsto_radial_tent_of_fixed_window M g hg p hδ hδ₀ hRic hpin hR hR₄
  have hc : Tendsto c atTop (𝓝 8) := by
    simpa [c] using (((hδ₀.sqrt.const_mul 6).mul_const R).const_add 8)
  have H := (((hc.add_const 4).mul hA).sub_const 4).const_mul (R^2)
  norm_num at H
  apply H.congr
  intro i
  have hV := riemannianBall_volume_real_pos (g i) (hg i) (p i) hR
  have hm := integral_quadraticBallCutoff_eq (g i) (hg i) (p i) hR
  change (∫ y, χ i y ∂μ i) = _ at hm
  change R^2 * ((c i + 4) * _ - 4) = _
  rw [hE i]
  change _ = (c i * (∫ y, χ i y ∂μ i) -
    4 * (R ^ 2 * (μ i).real (U i) - ∫ y, χ i y ∂μ i)) / (μ i).real (U i)
  rw [hm]
  change 0 < (μ i).real (U i) at hV
  let m := (μ i).real (U i)
  let T := ∫ y in U i, 1 - ((riemannianEDistOf (g i) (p i) y).toReal / R)^2 ∂μ i
  change R^2 * ((c i + 4) * (T/m) - 4) =
    (c i * (R^2 * T) - 4 * (R^2*m - R^2*T)) / m
  field_simp [show m ≠ 0 from hV.ne']
  ring

end DifferentialGeometry.FourManifold
