import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.BundleMeasure
import RicciFlow.CheegerNaber2015.SectionNorm.Flux.Bundle

/-! Cheeger–Naber (3.9) for arbitrary smooth sections, including critical zero levels. -/

noncomputable section
open Bundle Manifold CovariantDerivative MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Topology.Morse

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Along every decreasing sequence of positive regular levels, the geometric
flux converges to the singular part of the distributional Laplacian of |W|.
The test can be any continuous compactly supported function. -/
theorem tendsto_regularLevel_flux_bundle_norm_singularPart
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (W : Cₛ^∞⟮I; F, V⟯) {b : M → ℝ} (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x)
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, ‖W x‖ * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν)
    (hs : ν.singularPart (riemannianVolumeMeasure I M g) (frontier {x | ‖W x‖ = 0})ᶜ = 0)
    {r : ℕ → ℝ} (hra : Antitone r) (hr0 : Tendsto r atTop (𝓝 0)) (hrpos : ∀ i, 0 < r i)
    (hreg : ∀ j x, -(‖W x‖ ^ 2) = -((r j) ^ 2) →
      ¬ IsCriticalPointAt I (fun y => -(‖W y‖ ^ 2)) x)
    {φ : M → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => -(‖W y‖ ^ 2)),
      Tendsto (fun j => regularLevelIntegral I g (fun y => -(‖W y‖ ^ 2)) (-((r j) ^ 2))
        hf (hreg j) (fun x => φ x * Real.sqrt (normGradSqFun g (fun y => ‖W y‖) x)))
        atTop (𝓝 (∫ x, φ x ∂ν.singularPart (riemannianVolumeMeasure I M g))) := by
  let μ := riemannianVolumeMeasure I M g
  let Z := {x | ‖W x‖ = 0}
  let B := μ.withDensity (fun x => ENNReal.ofReal (b x))
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : IsLocallyFiniteMeasure B := IsLocallyFiniteMeasure.withDensity_ofReal hb
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : IsLocallyFiniteMeasure (ν.singularPart μ) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.singularPart_le ν μ)
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => ‖W y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using W.contMDiff.inner_bundle W.contMDiff
  have hq : Continuous (fun y => ‖W y‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using he.continuous.sqrt
  have hZ : MeasurableSet Z := (isClosed_eq hq continuous_const).measurableSet
  have hrestr := corrected_measure_restrict_zero_set_bundle_norm g cov hcov W hb hb0 hν hs
  have htarget := congrArg (fun τ : Measure M => ∫ x, φ x ∂τ) hrestr
  change (∫ x in Z, φ x ∂ν) = ∫ x, φ x ∂(ν.singularPart μ + B.restrict Z) at htarget
  rw [integral_add_measure (hφ.integrable_of_hasCompactSupport hφc)
    (hφ.integrable_of_hasCompactSupport hφc)] at htarget
  have hB : (∫ x in Z, φ x ∂B) = ∫ x in Z, b x * φ x ∂μ := by
    change (∫ x, φ x ∂(μ.withDensity (fun x => ENNReal.ofReal (b x))).restrict Z) = _
    rw [restrict_withDensity hZ, integral_withDensity_ofReal_continuous_nonneg _ hb hb0]
  rw [hB] at htarget
  have heq : (∫ x in Z, φ x ∂ν) - (∫ x in Z, b x * φ x ∂μ) = ∫ x, φ x ∂ν.singularPart μ := by
    linarith only [htarget]
  refine ⟨he.neg, ?_⟩
  exact heq ▸ tendsto_regularLevel_flux_on_zero_set_continuous g (fun _ => norm_nonneg _)
    he hb hb0 hν hra hr0 hrpos hreg hφ hφc

end DifferentialGeometry
