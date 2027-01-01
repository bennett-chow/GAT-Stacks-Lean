import RicciFlow.CheegerNaber2015.SectionNorm.RoughLaplacian
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.BundleNormRegularization
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.SqrtDistribution

/-! The weak lower bound for the norm of a smooth metric-bundle section, including its zeros. -/

noncomputable section
open Bundle Manifold CovariantDerivative MeasureTheory Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
  Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every locally integrable upper bound for the negative forcing controls the
negative distributional Laplacian of the norm, across the zero set. -/
theorem neg_bundle_norm_isLaplacianLEDistributionalOn
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (W : Cₛ^∞⟮I; F, V⟯) {b : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hb : LocallyIntegrableOn b U (riemannianVolumeMeasure I M g))
    (hb0 : ∀ x ∈ U, 0 ≤ b x)
    (hforce : ∀ x ∈ U, -b x ≤ inner ℝ (rawBundleConnLap g cov (fun y => W y) x)
      (‖W x‖⁻¹ • W x)) :
    IsLaplacianLEDistributionalOn g (fun x => -‖W x‖) b U := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let e : M → ℝ := fun x => ‖W x‖ ^ 2
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := by
    simpa only [real_inner_self_eq_norm_sq] using W.contMDiff.inner_bundle W.contMDiff
  have he0 (x : M) : 0 ≤ e x := sq_nonneg _
  let ε := fun i : ℕ => ((i : ℝ) + 1)⁻¹
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hε1 (i : ℕ) : ε i ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hεzero : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let q := fun i x => Real.sqrt (ε i + e x)
  have hq (i : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q i) := contMDiff_sqrt_pos_add e he he0 (hε i)
  have hweak (i : ℕ) : IsLaplacianLEDistributionalOn g (fun x => -q i x) b U := by
    apply IsLaplacianLEDistributionalOn.of_smooth g hU (hq i).neg hb
    intro x hx
    rw [Δ_g_neg (g := g) (hq i), ← laplacian_levi_eq g (hq i)]
    exact neg_le.mp (laplacian_regularized_bundle_norm_ge g cov hcov W
      BoundarylessManifold.isInteriorPoint (hb0 x hx) (hε i) (hforce x hx))
  have hnorm : Continuous (fun x => ‖W x‖) := by
    simpa only [e, Real.sqrt_sq (norm_nonneg _)] using he.continuous.sqrt
  refine ⟨hU, hnorm.neg.continuousOn.locallyIntegrableOn hU.measurableSet, hb, ?_⟩
  intro φ hφ hφU hφ0
  have ht := tendsto_integral_sqrt_add_mul (μ := μ) he.continuous (Δ_g_contMDiff g φ).continuous
    (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hφ)) hε1 hεzero
  have htest (i : ℕ) := (hweak i).test_le φ hφ hφU hφ0
  simp only [e, Real.sqrt_sq (norm_nonneg _)] at ht
  simp only [neg_mul, integral_neg] at htest ⊢
  exact le_of_tendsto ht.neg (Eventually.of_forall htest)

/-- The nonnegative error in (3.10), extended by zero wherever the section vanishes. -/
def sectionNormNegativeForcing
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (W : Cₛ^∞⟮I; F, V⟯) (x : M) : ℝ :=
  max 0 (-(inner ℝ (rawBundleConnLap g cov (fun y => W y) x) (W x) / ‖W x‖))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ F]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- Cauchy–Schwarz dominates the forcing by the norm of a smooth section. -/
theorem sectionNormNegativeForcing_le_norm
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (W : Cₛ^∞⟮I; F, V⟯) (x : M) :
    sectionNormNegativeForcing g cov W x ≤ ‖rawBundleConnLap g cov (fun y => W y) x‖ := by
  apply max_le (norm_nonneg _)
  by_cases hz : W x = 0
  · simp [hz]
  · apply neg_le.mp
    apply (le_div_iff₀ (norm_pos_iff.mpr hz)).mpr
    rw [neg_mul]
    exact (abs_le.mp (abs_real_inner_le_norm _ _)).1

/-- The least nonnegative forcing from the connection Laplacian of the section
is locally integrable and bounds the distributional Laplacian on the entire domain. -/
theorem neg_bundle_norm_isLaplacianLEDistributionalOn_negativeForcing
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (W : Cₛ^∞⟮I; F, V⟯) :
    IsLaplacianLEDistributionalOn g (fun x => -‖W x‖)
      (sectionNormNegativeForcing g cov W) univ := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let L := rawBundleConnLap g cov (fun y => W y)
  have hL := rawBundleConnLap_contMDiff g cov W
  have hnorm : Continuous (fun x => ‖W x‖) := by
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
      (W.contMDiff.inner_bundle W.contMDiff).continuous.sqrt
  have hLn : Continuous (fun x => ‖L x‖) := by
    simpa only [L, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
      (hL.inner_bundle hL).continuous.sqrt
  have hmeas : Measurable (sectionNormNegativeForcing g cov W) :=
    measurable_const.max (((hL.inner_bundle W.contMDiff).continuous.measurable.div
      hnorm.measurable).neg)
  have hb0 x : 0 ≤ sectionNormNegativeForcing g cov W x := le_max_left _ _
  apply neg_bundle_norm_isLaplacianLEDistributionalOn g cov hcov W isOpen_univ _
    (fun x _ => hb0 x)
  · intro x _
    rw [inner_smul_right, mul_comm, ← div_eq_mul_inv]
    exact neg_le.mp (le_max_right _ _)
  · apply (hLn.continuousOn.locallyIntegrableOn (μ := μ) MeasurableSet.univ).mono
      hmeas.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hb0 x), abs_of_nonneg (norm_nonneg _)] using
        sectionNormNegativeForcing_le_norm g cov W x

end DifferentialGeometry
