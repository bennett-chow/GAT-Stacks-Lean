/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapIntegration
import RicciFlow.Geometry.Manifold.SmoothMapOperations
import RicciFlow.Geometry.Metric.SmoothMetricVolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-!
# Actual Riemannian scalar integrals and total volume

Integration uses the pinned Riemannian measure. Total volume is its literal
real value on the whole compact manifold, including the empty case.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Integral.Measure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual change of Riemannian measure expressed with the existing bundled density. -/
theorem integral_eq_integral_density_mul
    (q h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    (∫ x, f x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M h) =
      ∫ x, (riemannianVolumeDensitySmoothMap q h * f) x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M q :=
  integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q h f

/-- Actual scalar Riemannian integration is jointly continuous in metric and smooth integrand. -/
theorem continuous_riemannianIntegral_joint :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × C^∞⟮𝓘(ℝ, E), M; ℝ⟯ =>
      ∫ x, z.2 x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M z.1) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hc : Continuous (fun y : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ =>
      ∫ x, (riemannianVolumeDensitySmoothMap z.1 y.1 * y.2) x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M z.1) :=
    (SmoothMapTopology.continuous_riemannianIntegral z.1).comp
      (((continuous_riemannianVolumeDensitySmoothMap_right z.1).comp continuous_fst).mul
        continuous_snd)
  exact (hc.congr (fun y => (integral_eq_integral_density_mul z.1 y.1 y.2).symm)).continuousAt

/-- Independent continuous metric and integrand families have continuous actual integrals. -/
theorem continuous_riemannianIntegral_of_continuous {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hg : Continuous g) (hf : Continuous f) :
    Continuous (fun p => ∫ x, f p x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (g p)) :=
  (continuous_riemannianIntegral_joint (E := E) (M := M)).comp
    (f := fun p => (g p, f p)) (hg.prodMk hf)

/-- Simultaneously converging metrics and integrands have converging actual integrals. -/
theorem tendsto_riemannianIntegral {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {h : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {f : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hg : Tendsto g l (𝓝 h)) (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun p => ∫ x, f p x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (g p)) l
      (𝓝 (∫ x, u x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M h)) :=
  ((continuous_riemannianIntegral_joint (E := E) (M := M)).tendsto (h, u)).comp
    (f := fun p => (g p, f p)) (hg.prodMk_nhds hf)

/-- The real value of the actual Riemannian volume measure on the whole manifold. -/
def riemannianTotalVolume (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : ℝ :=
  (riemannianVolumeMeasure 𝓘(ℝ, E) M g univ).toReal

/-- The genuine Riemannian measure has finite total mass on a compact manifold. -/
theorem riemannianVolumeMeasure_univ_lt_top (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    riemannianVolumeMeasure 𝓘(ℝ, E) M g univ < ⊤ := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact measure_lt_top _ _

/-- Real total volume is exactly the actual scalar integral of one. -/
theorem riemannianTotalVolume_eq_integral_one (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    riemannianTotalVolume g = ∫ _ : M, (1 : ℝ) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  rw [integral_const]
  simp only [smul_eq_mul, mul_one]
  rfl

/-- Total volume is nonnegative, including on the empty manifold. -/
theorem riemannianTotalVolume_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    0 ≤ riemannianTotalVolume g := ENNReal.toReal_nonneg

/-- A nonempty compact manifold has strictly positive real Riemannian volume. -/
theorem riemannianTotalVolume_pos [Nonempty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : 0 < riemannianTotalVolume g := by
  let := riemannianVolumeMeasure_isOpenPosMeasure g
  exact ENNReal.toReal_pos
    (ne_of_gt (isOpen_univ.measure_pos (riemannianVolumeMeasure 𝓘(ℝ, E) M g) univ_nonempty))
    (ne_of_lt (riemannianVolumeMeasure_univ_lt_top g))

/-- The empty manifold has zero actual total volume. -/
theorem riemannianTotalVolume_eq_zero_of_isEmpty [IsEmpty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : riemannianTotalVolume g = 0 := by
  have hu : (univ : Set M) = ∅ := by
    ext x
    exact isEmptyElim x
  simp [riemannianTotalVolume, hu]

/-- The total volume is the integral of its actual density relative to any reference metric. -/
theorem riemannianTotalVolume_eq_integral_density
    (q h : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    riemannianTotalVolume h =
      ∫ x, riemannianVolumeDensity q h x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M q := by
  rw [riemannianTotalVolume_eq_integral_one,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q h]
  simp only [smul_eq_mul, mul_one]

/-- The real value of the genuine total Riemannian measure varies continuously with the metric. -/
theorem continuous_riemannianTotalVolume :
    Continuous (riemannianTotalVolume (E := E) (M := M)) := by
  have hc := continuous_riemannianIntegral_of_continuous
    (continuous_id : Continuous (fun g : SmoothRiemannianMetric 𝓘(ℝ, E) M => g))
    (continuous_const (y := (1 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)))
  exact hc.congr (fun g => (riemannianTotalVolume_eq_integral_one g).symm)

/-- Actual total volumes are continuous for every continuous metric parameter family. -/
theorem continuous_riemannianTotalVolume_of_continuous {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} (hg : Continuous g) :
    Continuous (fun p => riemannianTotalVolume (g p)) :=
  continuous_riemannianTotalVolume.comp hg

/-- Actual total volumes converge along every convergent metric filter. -/
theorem tendsto_riemannianTotalVolume {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {h : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hg : Tendsto g l (𝓝 h)) :
    Tendsto (fun p => riemannianTotalVolume (g p)) l (𝓝 (riemannianTotalVolume h)) :=
  (continuous_riemannianTotalVolume.tendsto h).comp hg

end DifferentialGeometry.Integral.Measure
