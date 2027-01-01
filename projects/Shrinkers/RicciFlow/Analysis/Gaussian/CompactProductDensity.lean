/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.EuclideanDensity
import RicciFlow.Analysis.Integration.Measure.EuclideanProduct

/-! # The actual normalized Gaussian product density -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Analysis.Gaussian
variable {n : ℕ} {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] [Nonempty N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

theorem normalized_gaussian_product_density
    (h : SmoothRiemannianMetric J N) (v : ℝ≥0) (hv : v ≠ 0) :
    let vol := riemannianVolumeMeasure J N h
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod vol).withDensity
      (fun p => ENNReal.ofReal (euclideanGaussianDensity (v : ℝ) p.1 / (vol univ).toReal)) =
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x => Real.sqrt (v : ℝ) • x)).prod
        ((vol univ)⁻¹ • vol) := by
  intro vol
  let : IsFiniteMeasure vol := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let : vol.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  have hvol0 : vol univ ≠ 0 := NeZero.ne _
  have hc : 0 < (vol univ).toReal := ENNReal.toReal_pos hvol0 (measure_ne_top _ _)
  have hconst : vol.withDensity (fun _ => ENNReal.ofReal (((vol univ).toReal)⁻¹)) =
      (vol univ)⁻¹ • vol := by
    rw [withDensity_const, ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (euclideanGaussianDensity (v : ℝ) x)) := by
    unfold euclideanGaussianDensity
    fun_prop
  rw [map_stdGaussian_sqrt_eq_withDensity v hv, ← hconst, prod_withDensity hmeas measurable_const]
  congr 1
  funext p
  rw [div_eq_mul_inv, ENNReal.ofReal_mul]
  dsimp only [euclideanGaussianDensity]
  positivity

omit [Nonempty N] in
private theorem normalized_gaussian_density_measurable
    (h : SmoothRiemannianMetric J N) (v : ℝ≥0) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × N => ENNReal.ofReal
      (euclideanGaussianDensity (v : ℝ) p.1 /
        ((riemannianVolumeMeasure J N h) univ).toReal)) := by
  unfold euclideanGaussianDensity
  fun_prop

omit [Nonempty N] in
private theorem normalized_gaussian_density_nonneg
    (h : SmoothRiemannianMetric J N) (v : ℝ≥0) (p : EuclideanSpace ℝ (Fin n) × N) :
    0 ≤ euclideanGaussianDensity (v : ℝ) p.1 /
      ((riemannianVolumeMeasure J N h) univ).toReal := by
  unfold euclideanGaussianDensity
  positivity

theorem integrable_gaussian_product_iff_weighted_riemannian
    (h : SmoothRiemannianMetric J N) (v : ℝ≥0) (hv : v ≠ 0)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : EuclideanSpace ℝ (Fin n) × N → W) :
    let vol := riemannianVolumeMeasure J N h
    let η := ((stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun x => Real.sqrt (v : ℝ) • x)).prod ((vol univ)⁻¹ • vol)
    let g := (euclideanMetric (E := EuclideanSpace ℝ (Fin n))).prod h
    Integrable f η ↔ Integrable
      (fun p => (euclideanGaussianDensity (v : ℝ) p.1 / (vol univ).toReal) • f p)
      (riemannianVolumeMeasure (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod J)
        (EuclideanSpace ℝ (Fin n) × N) g) := by
  intro vol η g
  rw [← integrable_euclidean_product_volume_iff h]
  rw [show η = ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod vol).withDensity
      (fun p => ENNReal.ofReal (euclideanGaussianDensity (v : ℝ) p.1 / (vol univ).toReal))
    from (normalized_gaussian_product_density h v hv).symm]
  rw [integrable_withDensity_iff_integrable_smul' (normalized_gaussian_density_measurable h v)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [vol, ENNReal.toReal_ofReal (normalized_gaussian_density_nonneg h v _)]

theorem integral_gaussian_product_eq_weighted_riemannian
    (h : SmoothRiemannianMetric J N) (v : ℝ≥0) (hv : v ≠ 0)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : EuclideanSpace ℝ (Fin n) × N → W) :
    let vol := riemannianVolumeMeasure J N h
    let η := ((stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun x => Real.sqrt (v : ℝ) • x)).prod ((vol univ)⁻¹ • vol)
    let g := (euclideanMetric (E := EuclideanSpace ℝ (Fin n))).prod h
    (∫ p, f p ∂η) =
      ∫ p, (euclideanGaussianDensity (v : ℝ) p.1 / (vol univ).toReal) • f p
        ∂riemannianVolumeMeasure (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod J)
          (EuclideanSpace ℝ (Fin n) × N) g := by
  intro vol η g
  rw [← integral_euclidean_product_volume h]
  rw [show η = ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod vol).withDensity
      (fun p => ENNReal.ofReal (euclideanGaussianDensity (v : ℝ) p.1 / (vol univ).toReal))
    from (normalized_gaussian_product_density h v hv).symm]
  rw [integral_withDensity_eq_integral_toReal_smul (normalized_gaussian_density_measurable h v)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  dsimp only [vol]
  apply integral_congr_ae
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (normalized_gaussian_density_nonneg h v p)]

/-- The explicit normalized Gaussian product density has finite actual mass one. -/
theorem gaussian_product_density_integrable_mass_one
    (h : SmoothRiemannianMetric J N) (v : ℝ≥0) (hv : v ≠ 0) :
    let vol := riemannianVolumeMeasure J N h
    let g := (euclideanMetric (E := EuclideanSpace ℝ (Fin n))).prod h
    let k := fun p : EuclideanSpace ℝ (Fin n) × N =>
      euclideanGaussianDensity (v : ℝ) p.1 / (vol univ).toReal
    Integrable k (riemannianVolumeMeasure (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod J)
        (EuclideanSpace ℝ (Fin n) × N) g) ∧
      (∫ p, k p ∂riemannianVolumeMeasure (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod J)
        (EuclideanSpace ℝ (Fin n) × N) g) = 1 := by
  intro vol g k
  let : IsFiniteMeasure vol := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let : vol.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  let η := ((stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun x => Real.sqrt (v : ℝ) • x)).prod ((vol univ)⁻¹ • vol)
  have : IsProbabilityMeasure η := by
    dsimp only [η]
    infer_instance
  constructor
  · have hi : Integrable (fun _ : EuclideanSpace ℝ (Fin n) × N => (1 : ℝ)) η :=
      integrable_const 1
    simpa only [smul_eq_mul, mul_one] using
      (integrable_gaussian_product_iff_weighted_riemannian h v hv (fun _ => (1 : ℝ))).mp hi
  · have he := integral_gaussian_product_eq_weighted_riemannian
      (n := n) h v hv (fun _ => (1 : ℝ))
    change (∫ _p : EuclideanSpace ℝ (Fin n) × N, (1 : ℝ) ∂η) = _ at he
    simpa only [smul_eq_mul, mul_one, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul] using he.symm

end RicciFlow.Analysis.Gaussian
