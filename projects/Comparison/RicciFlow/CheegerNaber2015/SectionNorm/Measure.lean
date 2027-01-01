import RicciFlow.CheegerNaber2015.SectionNorm.Distribution
import RicciFlow.CheegerNaber2015.SectionNorm.Regular
import RicciFlow.CheegerNaber2015.SectionNorm.JordanBound
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianRNDensity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocallyFiniteLaplacianJordan

/-! The locally finite Laplacian of the norm of a smooth metric-bundle section,
its regular-locus density, and its nonnegative singular part. -/

noncomputable section
open Bundle Manifold CovariantDerivative MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure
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

section Norm
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

private theorem continuous_bundle_norm (W : Cₛ^∞⟮I; F, V⟯) : Continuous (fun x => ‖W x‖) := by
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    (W.contMDiff.inner_bundle W.contMDiff).continuous.sqrt

private theorem contMDiffOn_bundle_norm_off_zero (W : Cₛ^∞⟮I; F, V⟯) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => ‖W x‖) {x | ‖W x‖ = 0}ᶜ := by
  intro x hx
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ‖W x‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using W.contMDiff.inner_bundle W.contMDiff
  have h := (Real.contDiffAt_sqrt (pow_ne_zero 2 (show ‖W x‖ ≠ 0 from hx))).contMDiffAt.comp
    x hs.contMDiffAt
  change ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => Real.sqrt (‖W y‖ ^ 2)) x at h
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h.contMDiffWithinAt (s := {y | ‖W y‖ = 0}ᶜ)

end Norm

/-- One locally finite regular positive measure represents the norm Laplacian
after adding the continuous density `‖ΔW‖`. Its native Radon–Nikodym
derivative on the regular locus realizes (3.8), with the same added density. -/
theorem exists_regular_measure_bundle_norm_with_density
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (W : Cₛ^∞⟮I; F, V⟯) :
    let μ := riemannianVolumeMeasure I M g
    let L := rawBundleConnLap g cov (fun y => W y)
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ν.singularPart μ (frontier {x | ‖W x‖ = 0})ᶜ = 0 ∧
      (ν.rnDeriv μ =ᵐ[μ.restrict {x | ‖W x‖ = 0}ᶜ] fun x => ENNReal.ofReal
        ((inner ℝ (L x) (W x) +
          ∑ i : Fin (Module.finrank ℝ E), ‖cov (fun y => W y) x (smoothOrthoFrame g x i x)‖ ^ 2 -
          normGradSqFun g (fun y => ‖W y‖) x) / ‖W x‖ + ‖L x‖)) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, ‖W x‖ * ΔG g φ x ∂μ) + (∫ x, ‖L x‖ * φ x ∂μ) = ∫ x, φ x ∂ν := by
  intro μ L
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let Ls : Cₛ^∞⟮I; F, V⟯ := ⟨L, rawBundleConnLap_contMDiff g cov W⟩
  have hLc : Continuous (fun x => ‖L x‖) := continuous_bundle_norm Ls
  have hweak := neg_bundle_norm_isLaplacianLEDistributionalOn g cov hcov W isOpen_univ
    (hLc.continuousOn.locallyIntegrableOn MeasurableSet.univ) (fun x _ => norm_nonneg _) (by
      intro x _
      rw [inner_smul_right, mul_comm, ← div_eq_mul_inv]
      apply neg_le.mp
      exact (le_max_right _ _).trans (sectionNormNegativeForcing_le_norm g cov W x))
  obtain ⟨ν, hr, hf, hν⟩ := exists_regular_measure_of_laplacian_lower_bound g
    (continuous_bundle_norm W) hLc hweak
  let : ν.Regular := hr
  have hq := contMDiffOn_bundle_norm_off_zero W
  have hS := singularPart_inter_compl_frontier_zero_eq_zero_of_local_laplacian g hLc isOpen_univ
    (by simpa only [univ_inter] using hq) (fun φ hφ _ => hν φ hφ)
  have hU : IsOpen {x | ‖W x‖ = 0}ᶜ :=
    (isClosed_eq (continuous_bundle_norm W) continuous_const).isOpen_compl
  refine ⟨ν, hr, hf, by simpa only [univ_inter] using hS, ?_, hν⟩
  have hD := rnDeriv_laplacian_measure_eq_on_contMDiffOn g hLc hU hq hν
  filter_upwards [hD, ae_restrict_mem hU.measurableSet] with x hx hxU
  have hw : W x ≠ 0 := fun hz => hxU (norm_eq_zero.mpr hz)
  rw [hx, laplacian_bundle_norm_of_ne_zero g cov hcov W BoundarylessManifold.isInteriorPoint hw]

/-- On any boundaryless domain (in particular an open ball), the section norm
has a locally finite signed Laplacian. Its singular part is nonnegative and
supported on the zero-set frontier. Its negative Jordan part is dominated by
the exact negative forcing from the connection Laplacian. -/
theorem exists_jordan_bundle_norm_laplacian
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (W : Cₛ^∞⟮I; F, V⟯) :
    let μ := riemannianVolumeMeasure I M g
    ∃ P N : Measure M, P.Regular ∧ N.Regular ∧ IsFiniteMeasureOnCompacts P ∧
      IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≤ μ.withDensity (fun x => ENNReal.ofReal (sectionNormNegativeForcing g cov W x)) ∧
      N.singularPart μ = 0 ∧ P.singularPart μ (frontier {x | ‖W x‖ = 0})ᶜ = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, ‖W x‖ * ΔG g φ x ∂μ) = (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  intro μ
  obtain ⟨ν, hr, _, _, _, hν⟩ := exists_regular_measure_bundle_norm_with_density g cov hcov W
  let : ν.Regular := hr
  let Ls : Cₛ^∞⟮I; F, V⟯ := ⟨_, rawBundleConnLap_contMDiff g cov W⟩
  obtain ⟨P, N, hP, hN, hfP, hfN, hPN, _, hNs, hPs, hpair⟩ :=
    exists_locallyFinite_jordan_measures_of_laplacian_correction g
      (continuous_bundle_norm Ls) (fun x => norm_nonneg (Ls x))
      (contMDiffOn_bundle_norm_off_zero W) hν
  let : P.Regular := hP
  let : N.Regular := hN
  have hweak := neg_bundle_norm_isLaplacianLEDistributionalOn_negativeForcing g cov hcov W
  exact ⟨P, N, hP, hN, hfP, hfN, hPN,
    jordan_negative_le_withDensity_of_weak_bound g (fun _ => le_max_left _ _) hweak hPN hpair,
    hNs, hPs, hpair⟩

end DifferentialGeometry
