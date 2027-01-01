/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelComparisonMass
import RicciFlow.VolumeDichotomy.KernelDensityExtensionMass

/-! # The actual cutoff density of a closed comparison kernel

Constructs the global continuous subprobability representative from the source
kernel, comparison diffeomorphism, actual Riemannian volume Jacobian, and a
compact cutoff. No coordinate density identity is supplied as a premise.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff Topology ENNReal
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
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (V : TopologicalSpace.Opens N) : MeasurableSpace V := borel V
private local instance (V : TopologicalSpace.Opens N) : BorelSpace V := ⟨rfl⟩
/-- A globally continuous subprobability density on the original model,
identified exactly with the actual cutoff comparison kernel on its domain. -/
theorem exists_cutoff_comparison_kernel_density
    (q : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (Φ : U ≃ₘ⟮I, I⟯ V) (k : N → ℝ) (hk : Continuous k) (hk0 : ∀ y, 0 ≤ k y)
    (hmass : ∫⁻ y, ENNReal.ofReal (k y) ∂riemannianVolumeMeasure I N g ≤ 1)
    (χ : U → ℝ) (hχ : Continuous χ) (hsupp : HasCompactSupport χ)
    (hχ1 : ∀ x, χ x ≤ 1) :
    ∃ r : C(M, ℝ≥0∞), (∀ x, r x ≠ ⊤) ∧
      (∫⁻ x, r x ∂riemannianVolumeMeasure I M q ≤ 1) ∧
      (∀ x : U, r x = ENNReal.ofReal (χ x *
        (riemannianVolumeDensity (q.restrictOpen U)
          (Diffeomorph.pullbackMetric (g.restrictOpen V) Φ) x * k (Φ x)))) ∧
      (∀ x, x ∉ U → r x = 0) := by
  let J := riemannianVolumeDensity (q.restrictOpen U)
    (Diffeomorph.pullbackMetric (g.restrictOpen V) Φ)
  let f : U → ℝ := fun x => J x * k (Φ x)
  have hf : Continuous f := by
    exact (riemannianVolumeDensity_contMDiff (q.restrictOpen U)
      (Diffeomorph.pullbackMetric (g.restrictOpen V) Φ)).continuous.mul
        (hk.comp (continuous_subtype_val.comp Φ.continuous))
  let r : C(M, ℝ≥0∞) := ⟨cutoffExtendedKernelDensity U χ f,
    cutoffExtendedKernelDensity_continuous U χ f hχ hf hsupp⟩
  refine ⟨r, (fun x => ENNReal.ofReal_ne_top), ?_, ?_, ?_⟩
  · have hlocal : ∫⁻ x : V, ENNReal.ofReal (k x)
        ∂riemannianVolumeMeasure I V (g.restrictOpen V) ≤ 1 :=
      kernel_density_restrictOpen_mass_le_one g V (fun y => ENNReal.ofReal (k y)) hmass
    have hpb := comparisonKernelDensity_lintegral_le_one (q.restrictOpen U)
      (g.restrictOpen V) Φ (fun y => ENNReal.ofReal (k y))
      (ENNReal.measurable_ofReal.comp (hk.comp continuous_subtype_val).measurable)
      hlocal (fun _ => 1) (fun _ => le_rfl)
    simp only [one_mul] at hpb
    have he (x : U) : comparisonKernelDensity (q.restrictOpen U)
        (g.restrictOpen V) Φ (fun y => ENNReal.ofReal (k y)) x = ENNReal.ofReal (f x) := by
      exact (ENNReal.ofReal_mul (riemannianVolumeDensity_pos _ _ x).le).symm
    simp_rw [he] at hpb
    let ψ := cutoffExtendedKernelDensity U χ f
    have hs : Function.support ψ ⊆ U := by
      intro x hx
      by_contra h
      exact hx (cutoffExtendedKernelDensity_eq_zero U χ f h)
    change ∫⁻ x, ψ x ∂riemannianVolumeMeasure I M q ≤ 1
    rw [← setLIntegral_eq_of_support_subset hs]
    have ht := setLIntegral_restrictOpen q U U.isOpen.measurableSet (Subset.rfl) ψ
    dsimp only at ht
    have hpre : (Subtype.val ⁻¹' (U : Set M) : Set U) = univ := by
      ext x
      exact iff_of_true x.property (mem_univ x)
    rw [hpre, Measure.restrict_univ] at ht
    rw [← ht]
    apply le_trans (lintegral_mono (fun x => ?_)) hpb
    rw [show ψ x = ENNReal.ofReal (χ x * f x) from
      cutoffExtendedKernelDensity_apply U χ f x]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
      (mul_nonneg (riemannianVolumeDensity_pos _ _ x).le (hk0 _)) (hχ1 x))
  · intro x
    exact cutoffExtendedKernelDensity_apply U χ f x
  · intro x hx
    exact cutoffExtendedKernelDensity_eq_zero U χ f hx

end RicciFlow.VolumeDichotomy
