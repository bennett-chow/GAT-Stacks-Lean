/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionCollarErrors
import CheegerColdingNaber.Analysis.Elliptic.CompactCollarTests
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionEnergyLimit
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionLaplacianMeanSquare
import CheegerColdingNaber.Geometry.Metric.GradientEnergyL1
import CheegerColdingNaber.MeasureTheory.VaryingL1WeightedTests

/-! Compact coordinate tests in the original isometrically realized source balls. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure Geometry.Operator Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Scalar support in the limit constructs one compact smooth comparison
sequence on the original manifolds, with actual scalar, gradient and Laplacian
errors tending to zero. The source collar is obtained from the isometric
realization and original basepoints; no zero-measure sphere premise is needed. -/
theorem exists_compact_coordinate_comparison_tests_with_limits
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i)
      (riemannianBallOf (g i) (o i) 2) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {k : ℕ} (q : ∀ i, M i → EuclideanSpace ℝ (Fin k))
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) 2))
    (hLap : ∀ i α, ∀ x ∈ riemannianBallOf (g i) (o i) 2,
      laplacian (LeviCivita (g i)) (g i) (fun y => q i y α) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, C(riemannianClosedBallOf (g i) (o i) 1, Z))
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    {F : Z → EuclideanSpace ℝ (Fin k)} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, ‖q i x - F (e i x)‖ < ε)
    {ν : ProbabilityMeasure Z} {S : Set Z} (hS : IsCompact S)
    (hfull : ∀ᵐ z ∂(ν : Measure Z), z ∈ S) (hFOn : LipschitzOnWith 1 F S) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ α β, Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) 1,
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1))
      atTop (𝓝 0)) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one).map
      (e i)) atTop (𝓝 ν) →
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    (∀ ℓ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ,
      IsMinimalRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z))
        (ContinuousMap.toLp 2 ((ν : Measure Z).comap (Subtype.val : S → Z)) ℝ
          ⟨fun x : S => ℓ (F x), ℓ.continuous.comp hFOn.to_restrict.continuous⟩)
        ((memLp_const ‖ℓ‖).toLp (fun _ : S => ‖ℓ‖))) →
    ∀ p : Z, Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    ∀ r a b : ℝ, 0 ≤ r → r < a → a < b → b < 1 →
    ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
      (∀ᵐ z ∂(ν : Measure Z), r < dist p z → ψ (F z) = 0) →
      ∃ u : ∀ i, M i → ℝ,
        (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) ∧ (∀ i, HasCompactSupport (u i)) ∧
        (∀ i, tsupport (u i) ⊆ riemannianBallOf (g i) (o i) b) ∧
        (∀ᶠ i in atTop, EqOn (u i) (ψ ∘ q i) (riemannianBallOf (g i) (o i) a)) ∧
        Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
          (u i x - ψ (q i x)) ^ 2
          ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
          atTop (𝓝 0) ∧
        Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
          (g i).inner x (gradFun (g i) (u i) x - gradFun (g i) (ψ ∘ q i) x)
            (gradFun (g i) (u i) x - gradFun (g i) (ψ ∘ q i) x)
          ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
          atTop (𝓝 0) ∧
        Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
          (laplacian (LeviCivita (g i)) (g i) (u i) x -
            laplacian (LeviCivita (g i)) (g i) (ψ ∘ q i) x) ^ 2
          ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
          atTop (𝓝 0) ∧
        Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
          (laplacian (LeviCivita (g i)) (g i) (u i) x - ∑ α : Fin k,
            fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
              (F (e i x)) (EuclideanSpace.single α 1)) ^ 2
          ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
          atTop (𝓝 0) ∧
        (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
          T (e i x) * (g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x)
          ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
          atTop (𝓝 (∫ z, T z * ∑ α : Fin k,
            (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z)))) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGram hμ
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  intro hlinear p hp r a b hr hra hab hb ψ hψ hzero
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) 1
  let base (i : ℕ) : K i := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
    rw [riemannianEDistOf_self]; exact bot_le⟩
  let ps (i : ℕ) := e i (base i)
  have hcollars := tendsto_coordinate_composition_collar_errors_zero
    M g hg o zero_lt_one q (fun i => by simpa only [mul_one] using hq i)
    (fun i α x hx => hLap i α x (by simpa only [mul_one] using hx))
    (fun i => e i) (fun i => (e i).continuous) hF hclose hS hfull hFOn
    hGram hμ hlinear p ps hp r a hra ψ hψ hzero
  have hsets (i : ℕ) : {x : K i | (x : M i) ∉ riemannianBallOf (g i) (o i) a} =
      {x : K i | a ≤ dist (ps i) (e i x)} := by
    ext x
    change (¬riemannianEDistOf (g i) (o i) x < ENNReal.ofReal a) ↔
      a ≤ dist (e i (base i)) (e i x)
    rw [not_lt, ← he i (base i) x, edist_dist,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  let μs (i : ℕ) := riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one
  have hfin (i : ℕ) : IsFiniteMeasure (μs i : Measure (K i)) := inferInstance
  have hscalar : Tendsto (fun i => ∫ x : K i in
      {x | (x : M i) ∉ riemannianBallOf (g i) (o i) a},
      ((ψ ∘ q i) x) ^ 2 ∂(μs i : Measure (K i))) atTop (𝓝 0) := by
    apply hcollars.1.congr'
    apply Eventually.of_forall
    intro i
    change (∫ x : K i in {x | a ≤ dist (ps i) (e i x)},
      (ψ (q i x)) ^ 2 ∂(μs i : Measure (K i))) =
      ∫ x : K i in {x | (x : M i) ∉ riemannianBallOf (g i) (o i) a},
        (ψ (q i x)) ^ 2 ∂(μs i : Measure (K i))
    rw [hsets i]
  have hgrad : Tendsto (fun i => ∫ x : K i in
      {x | (x : M i) ∉ riemannianBallOf (g i) (o i) a},
      normGradSqFun (g i) (ψ ∘ q i) x ∂(μs i : Measure (K i))) atTop (𝓝 0) := by
    apply hcollars.2.1.congr'
    apply Eventually.of_forall
    intro i
    change (∫ x : K i in {x | a ≤ dist (ps i) (e i x)},
      normGradSqFun (g i) (ψ ∘ q i) x ∂(μs i : Measure (K i))) =
      ∫ x : K i in {x | (x : M i) ∉ riemannianBallOf (g i) (o i) a},
        normGradSqFun (g i) (ψ ∘ q i) x ∂(μs i : Measure (K i))
    rw [hsets i]
  have hlap : Tendsto (fun i => ∫ x : K i in
      {x | (x : M i) ∉ riemannianBallOf (g i) (o i) a},
      (laplacian (LeviCivita (g i)) (g i) (ψ ∘ q i) x) ^ 2
      ∂(μs i : Measure (K i))) atTop (𝓝 0) := by
    apply hcollars.2.2.congr'
    apply Eventually.of_forall
    intro i
    change (∫ x : K i in {x | a ≤ dist (ps i) (e i x)},
      (laplacian (LeviCivita (g i)) (g i) (ψ ∘ q i) x) ^ 2 ∂(μs i : Measure (K i))) =
      ∫ x : K i in {x | (x : M i) ∉ riemannianBallOf (g i) (o i) a},
        (laplacian (LeviCivita (g i)) (g i) (ψ ∘ q i) x) ^ 2 ∂(μs i : Measure (K i))
    rw [hsets i]
  obtain ⟨u, hu, huc, hus, hagree, hscalarErr, hgradErr, hlapErr⟩ :=
    exists_compact_tests_of_vanishing_collar_masses M g hg o hn
      (hr.trans hra.le) hab hb hRic (fun i => ψ ∘ q i)
      (fun i => hψ.contMDiff.comp_contMDiffOn (hq i))
      (fun i => (μs i : Measure (K i))) hfin hscalar hgrad hlap
  refine ⟨u, hu, huc, hus, hagree, hscalarErr, hgradErr, hlapErr, ?_, ?_⟩
  · let : ∀ i, CompactSpace (K i) := fun i =>
      isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) 1)
    have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) 2) :=
      isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
    have hKU (i : ℕ) : K i ⊆ riemannianBallOf (g i) (o i) 2 := by
      intro x hx
      exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (zero_le_one : (0 : ℝ) ≤ 1) |>.mpr (by norm_num))
    let U (i : ℕ) : C(K i, ℝ) := ⟨fun x => laplacian (LeviCivita (g i)) (g i) (u i) x,
      ((contMDiffOn_laplacian_leviCivita (g i) (hU i)
        (hu i).contMDiffOn).continuousOn.mono (hKU i)).domRestrict⟩
    let V (i : ℕ) : C(K i, ℝ) := ⟨fun x => laplacian (LeviCivita (g i)) (g i) (ψ ∘ q i) x,
      ((contMDiffOn_laplacian_leviCivita (g i) (hU i)
        (hψ.contMDiff.comp_contMDiffOn (hq i))).continuousOn.mono (hKU i)).domRestrict⟩
    let L : C(Z, ℝ) := ⟨fun z => ∑ α : Fin k,
      fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
        (F z) (EuclideanSpace.single α 1),
      continuous_finsetSum _ fun α _ =>
        ((((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous_fderiv
          (by simp)).clm_apply continuous_const).comp hF⟩
    let err (j : Fin 2) (i : ℕ) : C(K i, ℝ) :=
      ![U i - V i, V i - L.comp (e i)] j
    have herr (j : Fin 2) : Tendsto (fun i => ∫ x, (err j i x) ^ 2
        ∂(μs i : Measure (K i))) atTop (𝓝 0) := by
      fin_cases j
      · change Tendsto (fun i => ∫ x : K i, (U i x - V i x) ^ 2
          ∂(μs i : Measure (K i))) atTop (𝓝 0)
        simpa only [U, V] using! hlapErr
      · change Tendsto (fun i => ∫ x : K i, (V i x - L (e i x)) ^ 2
          ∂(μs i : Measure (K i))) atTop (𝓝 0)
        simpa only [V, L] using!
          tendsto_coordinate_composition_laplacian_mean_square M g hg o zero_lt_one q
            (fun i => by simpa only [mul_one] using hq i)
            (fun i α x hx => hLap i α x (by simpa only [mul_one] using hx))
            (fun i => e i) (fun i => (e i).continuous) hF hclose hGram ψ hψ
    have hh := tendsto_integral_sq_finite_sum_zero μs err herr
    simpa only [Fin.sum_univ_two, err, Matrix.cons_val_zero,
      Matrix.cons_val_one, ContinuousMap.sub_apply,
      ContinuousMap.comp_apply, sub_add_sub_cancel, K, μs, U, L] using! hh
  · let : ∀ i, CompactSpace (K i) := fun i =>
      isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) 1)
    have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) 2) :=
      isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
    have hKU (i : ℕ) : K i ⊆ riemannianBallOf (g i) (o i) 2 := by
      intro x hx
      exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (zero_le_one : (0 : ℝ) ≤ 1) |>.mpr (by norm_num))
    have hcont (i : ℕ) (a₀ b₀ : M i → ℝ)
        (ha : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ a₀ (riemannianBallOf (g i) (o i) 2))
        (hb₀ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b₀ (riemannianBallOf (g i) (o i) 2)) :
        Continuous (fun x : K i =>
          (g i).inner x (gradFun (g i) a₀ x) (gradFun (g i) b₀ x)) :=
      ((contMDiffOn_inner_gradFun (g i) (hU i) ha hb₀).continuousOn.mono
        (hKU i)).domRestrict
    have hψq (i : ℕ) := hψ.contMDiff.comp_contMDiffOn (hq i)
    let U (i : ℕ) : C(K i, ℝ) := ⟨fun x =>
      (g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x),
        hcont i _ _ (hu i).contMDiffOn (hu i).contMDiffOn⟩
    let V (i : ℕ) : C(K i, ℝ) := ⟨fun x =>
      (g i).inner x (gradFun (g i) (ψ ∘ q i) x) (gradFun (g i) (ψ ∘ q i) x),
        hcont i _ _ (hψq i) (hψq i)⟩
    have href (T : C(Z, ℝ)) : Tendsto (fun i => ∫ x : K i,
        T (e i x) * V i x ∂(μs i : Measure (K i)))
        atTop (𝓝 (∫ z, T z * ∑ α : Fin k,
          (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z))) := by
      simpa only [V, pow_two] using!
        tendsto_coordinate_composition_weighted_pairing M g hg o zero_lt_one q
          (fun i => by simpa only [mul_one] using hq i) (fun i => e i)
          (fun i => (e i).continuous) hF hclose hGram hμ ψ ψ hψ hψ T
    have href1 : Tendsto (fun i => ∫ x : K i, V i x ∂(μs i : Measure (K i)))
        atTop (𝓝 (∫ z, ∑ α : Fin k,
          (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z))) := by
      simpa only [ContinuousMap.const_apply, one_mul] using href (ContinuousMap.const Z 1)
    have hL1 : Tendsto (fun i => ∫ x : K i, |U i x - V i x| ∂(μs i : Measure (K i)))
        atTop (𝓝 0) := by
      apply tendsto_integral_abs_gradient_energy_sub M g (X := fun i => K i)
        (fun i => (μs i : Measure (K i))) (fun _ => Subtype.val) u (fun i => ψ ∘ q i)
        (fun i => (U i).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (fun i => (V i).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (fun i => (hcont i _ _ (hu i).contMDiffOn (hψq i)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) ?_ hgradErr
      refine ⟨(∫ z, ∑ α : Fin k,
        (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z)) + 1, ?_⟩
      exact (href1.eventually (gt_mem_nhds (by linarith))).mono fun _ hi => hi.le
    intro T
    have hzero := tendsto_weighted_integral_sub_of_continuous_L1_difference
      (fun i => (μs i : Measure (K i))) U V (fun i => T.comp (e i))
      (fun i x => T.norm_coe_le_norm (e i x)) hL1
    simpa only [K, μs, ContinuousMap.comp_apply, sub_add_cancel, zero_add, U] using!
      hzero.add (href T)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
