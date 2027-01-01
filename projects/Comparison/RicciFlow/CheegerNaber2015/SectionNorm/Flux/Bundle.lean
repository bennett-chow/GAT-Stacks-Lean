import RicciFlow.CheegerNaber2015.SectionNorm.Flux.ContinuousLimit
import RicciFlow.CheegerNaber2015.SectionNorm.Measure

/-! Boundary flux of a smooth bundle norm and the Lebesgue singular component. -/

noncomputable section
open Bundle Manifold CovariantDerivative MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Topology.Morse

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- When the zero-set frontier is volume-null, the zero-set restriction of the
represented Laplacian is exactly its Lebesgue singular part. The zero set
itself can have interior of positive volume. -/
theorem corrected_measure_restrict_zero_set_of_frontier_null
    (g : SmoothRiemannianMetric I M) {q b : M → ℝ} (hq : Continuous q) (hb : Continuous b)
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν)
    (hs : ν.singularPart (riemannianVolumeMeasure I M g) (frontier {x | q x = 0})ᶜ = 0)
    (hz : riemannianVolumeMeasure I M g (frontier {x | q x = 0}) = 0) :
    let μ := riemannianVolumeMeasure I M g
    let Z := {x | q x = 0}
    ν.restrict Z = ν.singularPart μ +
      (μ.withDensity (fun x => ENNReal.ofReal (b x))).restrict Z := by
  intro μ Z
  let T := frontier Z
  let B := μ.withDensity (fun x => ENNReal.ofReal (b x))
  let σ := ν.singularPart μ
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hZ : IsClosed Z := isClosed_eq hq continuous_const
  have hT : MeasurableSet T := isClosed_frontier.measurableSet
  have hZeq : Z = interior Z ∪ T := hZ.closure_eq.symm.trans (closure_eq_interior_union_frontier Z)
  have hJ := measure_restrict_eq_density_of_smooth_laplacian g hb
    (contMDiff_const (c := (0 : ℝ))) isOpen_interior
    (show EqOn (fun _ => (0 : ℝ)) q (interior Z) from
      fun x hx => (show x ∈ Z from interior_subset hx).symm) hν
  have hconst (x : M) : ΔG g ⟨fun _ => 0, contMDiff_const⟩ x = 0 :=
    Δ_g_const g 0 x
  have hJi : ν.restrict (interior Z) = B.restrict (interior Z) := by
    simpa only [B, μ, hconst, zero_add] using hJ
  have hBT : B.restrict T = 0 := Measure.restrict_eq_zero.mpr
    ((withDensity_absolutelyContinuous μ _) hz)
  have hacT : (μ.withDensity (ν.rnDeriv μ)).restrict T = 0 :=
    Measure.restrict_eq_zero.mpr ((withDensity_absolutelyContinuous μ _) hz)
  have hσ : σ.restrict T = σ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (show σ Tᶜ = 0 from hs))
  have hTν : ν.restrict T = σ := by
    conv_lhs => rw [← Measure.singularPart_add_rnDeriv ν μ]
    rw [Measure.restrict_add, hacT, add_zero]
    exact hσ
  change ν.restrict Z = σ + B.restrict Z
  rw [hZeq, Measure.restrict_union disjoint_interior_frontier hT,
    Measure.restrict_union disjoint_interior_frontier hT, hJi, hTν, hBT, add_zero, add_comm]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

/-- For a smooth bundle section on the original open manifold, one decreasing
sequence of geometric level surfaces works simultaneously for all continuous
compact tests. Their limit is the norm Laplacian restricted to its zero set.
When that set has volume-null frontier, the same limit is its singular part. -/
theorem exists_regular_flux_sequence_bundle_norm
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (W : Cₛ^∞⟮I; F, V⟯) :
    let μ := riemannianVolumeMeasure I M g
    let q := fun x => ‖W x‖
    let b := fun x => ‖rawBundleConnLap g cov (fun y => W y) x‖
    let Z := {x | q x = 0}
    let f := fun x => -(q x ^ 2)
    ∃ (ν : Measure M) (r : ℕ → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
      (hreg : ∀ j x, f x = -((r j) ^ 2) → ¬ IsCriticalPointAt I f x),
      ν.Regular ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧ (∀ j, 0 < r j) ∧
      (∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, q x * ΔG g φ x ∂μ) + (∫ x, b x * φ x ∂μ) = ∫ x, φ x ∂ν) ∧
      ∀ (φ : M → ℝ), Continuous φ → HasCompactSupport φ →
        let flux := fun j => regularLevelIntegral I g f (-((r j) ^ 2)) hf (hreg j)
          (fun x => φ x * Real.sqrt (normGradSqFun g q x))
        Tendsto flux atTop (𝓝 ((∫ x in Z, φ x ∂ν) - ∫ x in Z, b x * φ x ∂μ)) ∧
        (μ (frontier Z) = 0 → Tendsto flux atTop (𝓝 (∫ x, φ x ∂ν.singularPart μ))) := by
  intro μ q b Z f
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => q y ^ 2) := by
    simpa only [q, real_inner_self_eq_norm_sq] using W.contMDiff.inner_bundle W.contMDiff
  have hqc : Continuous q := by
    simpa only [q, Real.sqrt_sq (norm_nonneg _)] using he.continuous.sqrt
  have hL := rawBundleConnLap_contMDiff g cov W
  have hb : Continuous b := by
    simpa only [b, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
      (hL.inner_bundle hL).continuous.sqrt
  obtain ⟨ν, hνr, _, hsupport, _, hν⟩ :=
    exists_regular_measure_bundle_norm_with_density g cov hcov W
  let : ν.Regular := hνr
  obtain ⟨r, hra, hr0, hreg⟩ := exists_strictAnti_regular_radii_of_smooth_square he
  refine ⟨ν, r, he.neg, fun j => (hreg j).2, hνr, hra, hr0, fun j => (hreg j).1, hν, ?_⟩
  intro φ hφ hφc flux
  have ht := tendsto_regularLevel_flux_on_zero_set_continuous g (fun _ => norm_nonneg _)
    he hb (fun _ => norm_nonneg _) hν hra.antitone hr0
    (fun j => (hreg j).1) (fun j => (hreg j).2) hφ hφc
  refine ⟨ht, fun hz => ?_⟩
  let B := μ.withDensity (fun x => ENNReal.ofReal (b x))
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : IsLocallyFiniteMeasure B := IsLocallyFiniteMeasure.withDensity_ofReal hb
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : IsLocallyFiniteMeasure (ν.singularPart μ) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.singularPart_le ν μ)
  have hZ : MeasurableSet Z := (isClosed_eq hqc continuous_const).measurableSet
  have hd := corrected_measure_restrict_zero_set_of_frontier_null g hqc hb hν hsupport hz
  have htarget := congrArg (fun τ : Measure M => ∫ x, φ x ∂τ) hd
  change (∫ x in Z, φ x ∂ν) = ∫ x, φ x ∂(ν.singularPart μ + B.restrict Z) at htarget
  rw [integral_add_measure (hφ.integrable_of_hasCompactSupport hφc)
    (hφ.integrable_of_hasCompactSupport hφc)] at htarget
  have hB : (∫ x in Z, φ x ∂B) = ∫ x in Z, b x * φ x ∂μ := by
    rw [show B = μ.withDensity (fun x => ENNReal.ofReal (b x)) from rfl,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (f := fun x => ENNReal.ofReal (b x))
        (ENNReal.measurable_ofReal.comp hb.measurable)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) φ hZ]
    simp only [b, ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]
  rw [hB] at htarget
  have heq : (∫ x in Z, φ x ∂ν) - (∫ x in Z, b x * φ x ∂μ) = ∫ x, φ x ∂ν.singularPart μ := by
    linarith only [htarget]
  rw [← heq]
  exact ht

end DifferentialGeometry
