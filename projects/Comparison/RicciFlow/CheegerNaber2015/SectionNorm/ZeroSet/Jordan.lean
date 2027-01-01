import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.Flux

/-! The singular boundary flux in the native locally finite Jordan representation. -/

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

omit [I.Boundaryless] in
private theorem eq_singularPart_of_pair_test
    (μ : Measure M) [SigmaFinite μ] {P N ν B : Measure M}
    [P.Regular] [N.Regular] [ν.Regular] [B.Regular]
    (hn : N.singularPart μ = 0) (hb : B ≪ μ)
    (h : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, φ x ∂P) - (∫ x, φ x ∂N) = (∫ x, φ x ∂ν) - ∫ x, φ x ∂B) :
    P.singularPart μ = ν.singularPart μ := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hregular (α β : Measure M) [α.Regular] [β.Regular] : (α + β).Regular := by
    let : IsFiniteMeasureOnCompacts (α + β) := ⟨fun K hK => by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
    infer_instance
  let : (P + B).Regular := hregular P B
  let : (ν + N).Regular := hregular ν N
  have heq : P + B = ν + N := by
    apply measure_eq_of_integral_eq_smooth_compact (I := I)
    intro φ hc
    rw [integral_add_measure (φ.contMDiff.continuous.integrable_of_hasCompactSupport hc)
      (φ.contMDiff.continuous.integrable_of_hasCompactSupport hc),
      integral_add_measure (φ.contMDiff.continuous.integrable_of_hasCompactSupport hc)
        (φ.contMDiff.continuous.integrable_of_hasCompactSupport hc)]
    linarith only [h φ hc]
  have hs := congrArg (fun τ : Measure M => τ.singularPart μ) heq
  simpa only [Measure.singularPart_add, Measure.singularPart_eq_zero_of_ac hb, hn, add_zero]
    using hs

/-- Cheeger–Naber (3.9). One decreasing sequence of positive regular radii
represents the singular part of the positive Jordan measure of Δ|W| on
every compact continuous test. The negative Jordan measure is absolutely
continuous and satisfies the sharp forcing bound. -/
theorem exists_regular_singular_flux_sequence_bundle_norm
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible) (W : Cₛ^∞⟮I; F, V⟯) :
    let μ := riemannianVolumeMeasure I M g
    let q := fun x => ‖W x‖
    let f := fun x => -(q x ^ 2)
    ∃ (P N : Measure M) (r : ℕ → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
      (hreg : ∀ j x, f x = -((r j) ^ 2) → ¬ IsCriticalPointAt I f x),
      P.Regular ∧ N.Regular ∧ P ⟂ₘ N ∧ N.singularPart μ = 0 ∧
      N ≤ μ.withDensity (fun x => ENNReal.ofReal (sectionNormNegativeForcing g cov W x)) ∧
      P.singularPart μ (frontier {x | q x = 0})ᶜ = 0 ∧
      StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧ (∀ j, 0 < r j) ∧
      (∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, q x * ΔG g φ x ∂μ) = (∫ x, φ x ∂P) - ∫ x, φ x ∂N) ∧
      ∀ φ : M → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun j => regularLevelIntegral I g f (-((r j) ^ 2)) hf (hreg j)
          (fun x => φ x * Real.sqrt (normGradSqFun g q x)))
          atTop (𝓝 (∫ x, φ x ∂P.singularPart μ)) := by
  intro μ q f
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let b := fun x => ‖rawBundleConnLap g cov (fun y => W y) x‖
  let B := μ.withDensity (fun x => ENNReal.ofReal (b x))
  have hL := rawBundleConnLap_contMDiff g cov W
  have hb : Continuous b := by
    simpa only [b, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
      (hL.inner_bundle hL).continuous.sqrt
  let : IsLocallyFiniteMeasure B := IsLocallyFiniteMeasure.withDensity_ofReal hb
  obtain ⟨ν, hνr, _, hs, _, hν⟩ := exists_regular_measure_bundle_norm_with_density g cov hcov W
  let : ν.Regular := hνr
  obtain ⟨P, N, hP, hN, _, _, hPN, hbound, hns, hps, hpair⟩ :=
    exists_jordan_bundle_norm_laplacian g cov hcov W
  let : P.Regular := hP
  let : N.Regular := hN
  have heq : P.singularPart μ = ν.singularPart μ := by
    apply eq_singularPart_of_pair_test (I := I) μ (N := N) (B := B) hns
      (withDensity_absolutelyContinuous μ _)
    intro φ hc
    rw [← hpair φ hc, show B = _ from rfl,
      integral_withDensity_ofReal_continuous_nonneg μ hb (fun _ => norm_nonneg _)]
    exact eq_sub_of_add_eq (hν φ hc)
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => q y ^ 2) := by
    simpa only [q, real_inner_self_eq_norm_sq] using W.contMDiff.inner_bundle W.contMDiff
  obtain ⟨r, hra, hr0, hreg⟩ := exists_strictAnti_regular_radii_of_smooth_square he
  refine ⟨P, N, r, he.neg, fun j => (hreg j).2, hP, hN, hPN, hns, hbound, hps,
    hra, hr0, fun j => (hreg j).1, hpair, ?_⟩
  intro φ hφ hc
  obtain ⟨_, ht⟩ := tendsto_regularLevel_flux_bundle_norm_singularPart g cov hcov W hb
    (fun _ => norm_nonneg _) hν hs hra.antitone hr0 (fun j => (hreg j).1)
    (fun j => (hreg j).2) hφ hc
  rw [heq]
  exact ht

end DifferentialGeometry
