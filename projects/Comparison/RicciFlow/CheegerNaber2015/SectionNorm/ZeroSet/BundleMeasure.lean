import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.Smooth
import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.BundleEnergy
import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.Decomposition

/-! The norm Laplacian restricted to the zero set of a smooth metric-bundle section. -/

noncomputable section
open Bundle Manifold CovariantDerivative MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The covariant derivative of a smooth section vanishes volume-almost
everywhere on its zero set, including positive-volume zero sets. -/
theorem ae_bundleDerivativeEnergy_eq_zero_on_zero_set (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (W : Cₛ^∞⟮I; F, V⟯) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, ‖W x‖ = 0 → bundleDerivativeEnergy g cov W x = 0 := by
  let e : C^∞⟮I, M; ℝ⟯ := ⟨_, W.contMDiff.inner_bundle W.contMDiff⟩
  filter_upwards [ae_laplacian_eq_zero_on_critical_set g e] with x hx hz
  have hw : W x = 0 := norm_eq_zero.mp hz
  have hmin : IsLocalMin (e : M → ℝ) x := Eventually.of_forall (fun y => by
    change inner ℝ (W x) (W x) ≤ inner ℝ (W y) (W y)
    rw [hw, inner_zero_left]
    exact real_inner_self_nonneg)
  have hgrad := gradientFun_eq_zero_of_isLocalMin g hmin (e.contMDiff.mdifferentiableAt (by simp))
  have hcrit : mfderiv I 𝓘(ℝ, ℝ) (e : M → ℝ) x = 0 := by
    apply (normGradSqFun_eq_zero_iff (g := g)).mp
    change g.inner x (gradientFun g e x) (gradientFun g e x) = 0
    rw [hgrad, map_zero]
  rw [bundleDerivativeEnergy_eq_laplacian g cov hcov W x]
  change laplacian (LeviCivita g) g e x / 2 - _ = 0
  rw [laplacian_levi_eq g e.contMDiff]
  change ΔG g e x / 2 - _ = 0
  rw [hx hcrit, hw, inner_zero_right]
  norm_num

/-- The Laplacian of the norm vanishes on the zero-energy locus in the sense
of measures, including for sections with nontrivial zero sets. -/
theorem corrected_measure_restrict_zero_energy_bundle_norm
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (W : Cₛ^∞⟮I; F, V⟯) {b : M → ℝ} (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x)
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, ‖W x‖ * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν) :
    let S := {x | bundleDerivativeEnergy g cov W x = 0}
    ν.restrict S = ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (b x))).restrict S := by
  intro S
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let B := μ.withDensity (fun x => ENNReal.ofReal (b x))
  let : IsLocallyFiniteMeasure B := IsLocallyFiniteMeasure.withDensity_ofReal hb
  let a : C^∞⟮I, M; ℝ⟯ := ⟨_, bundleDerivativeEnergy_contMDiff g cov hcov W⟩
  let e := fun x => ‖W x‖ ^ 2
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := by
    simpa only [e, real_inner_self_eq_norm_sq] using W.contMDiff.inner_bundle W.contMDiff
  let ε := fun i : ℕ => ((i : ℝ) + 1)⁻¹
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hε1 (i : ℕ) : ε i ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let u (i : ℕ) : C^∞⟮I, M; ℝ⟯ := ⟨fun x => Real.sqrt (ε i + e x),
    contMDiff_sqrt_pos_add e he (fun _ => sq_nonneg _) (hε i)⟩
  change ν.restrict S = B.restrict S
  apply restrict_eq_on_zero_energy_of_laplacian_approximants g (fun x => ‖W x‖) a
    (bundleDerivativeEnergy_nonneg g cov W) u (fun i x =>
      regularized_bundle_norm_grad_sq_le g cov hcov W (hε i) x)
  · intro φ hc
    have h := tendsto_integral_sqrt_add_mul (μ := μ) he.continuous (Δ_g_contMDiff g φ).continuous
      (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hc)) hε1 hε0
    change Tendsto (fun i => ∫ x, Real.sqrt (ε i + e x) * ΔG g φ x ∂μ) atTop
      (𝓝 (∫ x, ‖W x‖ * ΔG g φ x ∂μ))
    simpa only [e, Real.sqrt_sq (norm_nonneg _)] using h
  · intro φ hc
    rw [show B = _ from rfl, integral_withDensity_ofReal_continuous_nonneg μ hb hb0]
    exact eq_sub_of_add_eq (hν φ hc)

/-- The restriction of the distributional norm Laplacian to its entire zero
set equals its Lebesgue singular component. The correcting volume density
is tracked explicitly, so the identity also applies on infinite-volume manifolds. -/
theorem corrected_measure_restrict_zero_set_bundle_norm
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (W : Cₛ^∞⟮I; F, V⟯) {b : M → ℝ} (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x)
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, ‖W x‖ * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν)
    (hs : ν.singularPart (riemannianVolumeMeasure I M g) (frontier {x | ‖W x‖ = 0})ᶜ = 0) :
    let μ := riemannianVolumeMeasure I M g
    let Z := {x | ‖W x‖ = 0}
    ν.restrict Z = ν.singularPart μ +
      (μ.withDensity (fun x => ENNReal.ofReal (b x))).restrict Z := by
  intro μ Z
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hc : Continuous (fun x => ‖W x‖) := by
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
      (W.contMDiff.inner_bundle W.contMDiff).continuous.sqrt
  have hZ : IsClosed Z := isClosed_eq hc continuous_const
  have hF : IsClosed {x | bundleDerivativeEnergy g cov W x = 0} :=
    isClosed_eq (bundleDerivativeEnergy_contMDiff g cov hcov W).continuous continuous_const
  apply Measure.restrict_eq_singularPart_add_restrict_of_ae_cover hZ.measurableSet hF.measurableSet
    (measure_mono_null (compl_subset_compl.mpr hZ.frontier_subset) hs)
    (withDensity_absolutelyContinuous μ _)
    (corrected_measure_restrict_zero_energy_bundle_norm g cov hcov W hb hb0 hν)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_bundleDerivativeEnergy_eq_zero_on_zero_set g cov hcov W] with x hx hy
  exact hy.2 (hx hy.1)

end DifferentialGeometry
