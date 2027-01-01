/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ComparisonKernelMass
import RicciFlow.VolumeDichotomy.CompactWeightedError

/-! # Actual compact weak-error transfer with the exterior mass retained -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A general exterior baseline: zero for heat residual and one for the Gram
defect. This equality retains the actual source probability outside the chart. -/
theorem source_error_integral_eq_baseline_add
    (Φ : PartialDiffeomorph I I M N ∞)
    (q G : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens M) (hUs : (U : Set M) ⊆ Φ.source)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      G.inner x v w = g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w))
    {C : Set M} (hC : IsCompact C) (hCU : C ⊆ U)
    (ρ : N → ℝ≥0) (hρ : Continuous ρ)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I N g).withDensity
      (fun y => (ρ y : ℝ≥0∞)))]
    (b : ℝ) (e : N → ℝ) (he : Continuous e) (hout : ∀ y, y ∉ Φ '' C → e y = b) :
    ∫ y, e y ∂(riemannianVolumeMeasure I N g).withDensity (fun y => (ρ y : ℝ≥0∞)) =
      b + ∫ x in C, (e (Φ x) - b) * (ρ (Φ x) : ℝ) * riemannianVolumeDensity q G x
        ∂riemannianVolumeMeasure I M q := by
  let μ := (riemannianVolumeMeasure I N g).withDensity (fun y => (ρ y : ℝ≥0∞))
  have hc : Continuous (fun y => e y - b) := he.sub continuous_const
  have him : IsCompact (Φ '' C) := hC.image_of_continuousOn
    (Φ.contMDiffOn_toFun.continuousOn.mono (hCU.trans hUs))
  have hs : Function.support (fun y => e y - b) ⊆ Φ '' C := by
    intro y hy
    by_contra h
    exact hy (by change e y - b = 0; rw [hout y h, sub_self])
  have hi : Integrable (fun y => e y - b) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact him hs)
  have hei : Integrable e μ := by
    convert hi.add (integrable_const b) using 1
    funext y
    change e y = (e y - b) + b
    ring
  have hbase : (∫ y, e y ∂μ) = b + ∫ y, e y - b ∂μ := by
    rw [integral_sub hei (integrable_const b)]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [hbase, compact_kernel_error_integral_eq Φ q G g U hUs hmetric hC hCU ρ hρ
    (fun y => e y - b) hc (fun y hy => by rw [hout y hy, sub_self])]

/-- Quantitative error transfer using the actual comparison Jacobian and the
actual closed kernel mass. Differential-operator error and density error enter
separately; neither a transferred weak-map conclusion nor tail control is assumed. -/
theorem actual_compact_error_integral_difference_le
    (Φ : PartialDiffeomorph I I M N ∞)
    (q G : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens M) (hUs : (U : Set M) ⊆ Φ.source)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      G.inner x v w = g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w))
    {C : Set M} (hC : IsCompact C) (hCU : C ⊆ U)
    (ρ : N → ℝ≥0) (hρ : Continuous ρ)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I N g).withDensity
      (fun y => (ρ y : ℝ≥0∞)))]
    (b : ℝ) (e : N → ℝ) (he : Continuous e) (hout : ∀ y, y ∉ Φ '' C → e y = b)
    (f r : M → ℝ) (hf : ContinuousOn f C) (hr : ContinuousOn r C)
    {A η : ℝ} (hη : 0 ≤ η) (hbound : ∀ x ∈ C, |f x| ≤ A)
    (hferr : ∀ x ∈ C, |(e (Φ x) - b) - f x| ≤ η)
    (hrerr : ∀ x ∈ C,
      |(ρ (Φ x) : ℝ) * riemannianVolumeDensity q G x - r x| ≤ η) :
    |(∫ y, e y ∂(riemannianVolumeMeasure I N g).withDensity (fun y => (ρ y : ℝ≥0∞))) -
      (b + ∫ x in C, f x * r x ∂riemannianVolumeMeasure I M q)| ≤
        η + A * η * (riemannianVolumeMeasure I M q).real C := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M q) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hΦ := Φ.contMDiffOn_toFun.continuousOn.mono (hCU.trans hUs)
  let r' : M → ℝ := fun x => (ρ (Φ x) : ℝ) * riemannianVolumeDensity q G x
  have hr' : ContinuousOn r' C :=
    ((NNReal.continuous_coe.comp hρ).comp_continuousOn hΦ).mul
      (riemannianVolumeDensity_contMDiff q G).continuous.continuousOn
  have he' : ContinuousOn (fun x => e (Φ x) - b) C :=
    (he.comp_continuousOn hΦ).sub continuousOn_const
  have hb := compact_weighted_error_le (riemannianVolumeMeasure I M q) hC.measurableSet
    hC.measure_lt_top f (fun x => e (Φ x) - b) r r'
    ((hf.mul hr).integrableOn_compact hC) ((he'.mul hr').integrableOn_compact hC)
    ((hf.mul hr').integrableOn_compact hC) (hr'.integrableOn_compact hC)
    (fun x _ => mul_nonneg (ρ (Φ x)).coe_nonneg (riemannianVolumeDensity_pos q G x).le)
    (comparison_compact_kernel_density_mass_le_one Φ q G g U hUs hmetric hC hCU ρ hρ)
    hη hbound hferr hrerr
  rw [source_error_integral_eq_baseline_add Φ q G g U hUs hmetric hC hCU ρ hρ b e he hout]
  have hI : (∫ x in C, (e (Φ x) - b) * (ρ (Φ x) : ℝ) *
      riemannianVolumeDensity q G x ∂riemannianVolumeMeasure I M q) =
      ∫ x in C, (e (Φ x) - b) * r' x ∂riemannianVolumeMeasure I M q := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by dsimp only [r']; ring)
  rw [hI]
  simpa only [add_sub_add_left_eq_sub] using hb

end RicciFlow.VolumeDichotomy
