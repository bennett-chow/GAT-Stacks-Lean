/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.KernelComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Solution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm

/-! # Scalar Duhamel from generic positive-source comparison

The external analytic input concerns arbitrary nonnegative inhomogeneous heat
supersolutions. The scalar evolution identity is proved using the pinned
canonical Ricci-flow solution and its checked intrinsic scalar evolution.
The pinned tensor norm is `inner0S Ric Ric`; the source is exactly twice
`scalarCanonicalRicciSq`, with no additional normalization factor.
-/
noncomputable section
open Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def scalarEvolutionInterval : RealTimeInterval :=
  RealTimeInterval.infiniteOpen 1 0 zero_lt_one

private theorem scalarEvolutionInterval_subset :
    scalarEvolutionInterval.carrier ⊆ canonicalTimeDomain 1 := by
  intro t ht
  rw [mem_canonicalTimeDomain_iff]
  change t < 1 at ht
  linarith

/-- The canonical scalar field obeys the intrinsic scalar evolution equation,
including at the endpoints of any past-time slab by restriction. -/
theorem scalarCanonicalScalar_evolution
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {s t : ℝ}
    (ht : t ∈ Icc s 0) (x : M) :
    HasDerivWithinAt (fun v => scalarCanonicalScalar hn v x)
      (laplacian (LeviCivita (scalarCanonicalMetric hn t))
        (scalarCanonicalMetric hn t) (scalarCanonicalScalar hn t) x +
          2 * scalarCanonicalRicciSq hn t x) (Icc s 0) t := by
  let S := canonicalSolutionOn g f 1 hn.1 hn.2.1 scalarEvolutionInterval
  have hS := canonicalSolutionOn_isSolutionOn g f 1 hn.1 hn.2.1
    scalarEvolutionInterval scalarEvolutionInterval_subset
  have hlt : t < 1 := lt_of_le_of_lt ht.2 zero_lt_one
  let tr : scalarEvolutionInterval.RegularTime := ⟨t, hlt⟩
  have hd := scalarEvolution_of_isSolution S hS (flowG S)
    (fun _ => rfl) (fun _ => rfl) tr x
  have hd' : HasDerivWithinAt (fun v => scalarCanonicalScalar hn v x)
      (laplacian (LeviCivita (scalarCanonicalMetric hn t))
        (scalarCanonicalMetric hn t) (scalarCanonicalScalar hn t) x +
          2 * scalarCanonicalRicciSq hn t x) (Iio 1) t := hd
  exact (hd'.hasDerivAt (Iio_mem_nhds hlt)).hasDerivWithinAt

/-- Joint continuity comes from the actual canonical solution's regularity. -/
theorem scalarCanonicalScalar_continuousOn
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (s : ℝ) :
    ContinuousOn (Function.uncurry (scalarCanonicalScalar hn))
      (Icc s 0 ×ˢ (univ : Set M)) := by
  have hc := (canonicalSolutionOn_isSolutionOn g f 1 hn.1 hn.2.1
    scalarEvolutionInterval scalarEvolutionInterval_subset).scalarCont
  exact hc.mono (prod_mono (fun _ ht => lt_of_le_of_lt ht.2 zero_lt_one) Subset.rfl)

/-- The Ricci source has genuine joint continuity from the canonical metric
and Ricci tensor families. -/
theorem scalarCanonicalRicciSq_continuousOn
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (s : ℝ) :
    ContinuousOn (Function.uncurry (scalarCanonicalRicciSq hn))
      (Icc s 0 ×ˢ (univ : Set M)) := by
  let S := canonicalSolutionOn g f 1 hn.1 hn.2.1 scalarEvolutionInterval
  have hS := canonicalSolutionOn_isSolutionOn g f 1 hn.1 hn.2.1
    scalarEvolutionInterval scalarEvolutionInterval_subset
  have hnorm := Tensor0SBundle.continuous_normSq0S_family
    S.family.metric (fun t x => S.ricci t x)
    hS.smoothMetric.metricTensor_cont hS.ricciCont
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous (fun p : Icc s 0 ×ˢ (univ : Set M) =>
      ((⟨p.1.1, lt_of_le_of_lt p.2.1.2 zero_lt_one⟩ : Iio (1 : ℝ)), p.1.2)) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  apply (hnorm.comp hmap).congr
  intro p
  rfl

/-- Nonnegative inhomogeneous comparison on the fixed model for arbitrary
fields and source. This is an external Dirichlet-exhaustion/Duhamel input,
not a scalar-specific dissipation assumption. -/
def PositiveSourceDuhamelComparisonStatement
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M) : Prop :=
  ∀ (x : M) (s : ℝ), s < 0 → ∀ U Q : ℝ → M → ℝ,
    ContinuousOn (Function.uncurry U) (Icc s 0 ×ˢ (univ : Set M)) →
    ContinuousOn (Function.uncurry Q) (Icc s 0 ×ˢ (univ : Set M)) →
    (∀ t ∈ Icc s 0, ContMDiff I 𝓘(ℝ) ∞ (U t)) →
    (∀ t ∈ Icc s 0, ∀ y : M, 0 ≤ U t y) →
    (∀ t ∈ Icc s 0, ∀ y : M, 0 ≤ Q t y) →
    (∀ t ∈ Icc s 0, ∀ y : M, ∃ d : ℝ,
      HasDerivWithinAt (fun v => U v y) d (Icc s 0) t ∧
      laplacian (LeviCivita (scalarCanonicalMetric hn t))
        (scalarCanonicalMetric hn t) (U t) y + Q t y ≤ d) →
    Integrable (U s) (μ x s) ∧
      (∀ᵐ t ∂(volume.restrict (Icc s 0)), Integrable (Q t) (μ x t)) ∧
      IntegrableOn (fun t => ∫ y, Q t y ∂μ x t) (Icc s 0) ∧
      (∫ y, U s y ∂μ x s) + (∫ t in Icc s 0, ∫ y, Q t y ∂μ x t) ≤ U 0 x

/-- Zero source recovers homogeneous supersolution comparison, so a single
external comparison input suffices for both moment and dissipation arguments. -/
theorem nonnegativeHeatComparison_of_positiveSourceComparison
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (hcompare : PositiveSourceDuhamelComparisonStatement hn μ) :
    NonnegativeHeatSupersolutionComparisonStatement hn μ := by
  intro x s hs U hjoint hspace hheat hnonneg
  obtain ⟨hint, _, _, hineq⟩ := hcompare x s hs U (fun _ _ => 0)
    hjoint continuousOn_const hspace hnonneg (fun _ _ _ => le_refl 0)
    (fun t ht y => by
      obtain ⟨d, hd, hle⟩ := hheat t ht y
      exact ⟨d, hd, by simpa only [add_zero] using hle⟩)
  exact ⟨hint, by simpa only [integral_zero, add_zero] using hineq⟩

/-- The scalar-specific Duhamel statement is a consequence of generic
positive-source comparison and the checked scalar evolution. -/
theorem scalarDuhamelStatement_of_positiveSourceComparison
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (hcompare : PositiveSourceDuhamelComparisonStatement hn μ) :
    ScalarDuhamelStatement hn μ := by
  intro x s hs
  have hscalar (t : ℝ) (ht : t ∈ Icc s 0) (y : M) :
      0 ≤ scalarCanonicalScalar hn t y := by
    have htd : t ∈ canonicalTimeDomain 1 := by
      rw [mem_canonicalTimeDomain_iff]
      linarith [ht.2]
    have heq := canonicalMetricFamily_eq g f 1 hn.1 hn.2.1 htd
    dsimp only [scalarCanonicalScalar, scalarCanonicalMetric]
    rw [heq, canonicalMetric_scalar]
    exact mul_nonneg (inv_nonneg.mpr (by linarith [ht.2]))
      (normalizedGradientRicciSoliton_scalar_nonneg hn _)
  have hsource (t : ℝ) (_ht : t ∈ Icc s 0) (y : M) :
      0 ≤ 2 * scalarCanonicalRicciSq hn t y :=
    mul_nonneg (by norm_num) (Tensor0SBundle.normSq0S_nonneg _ _ _ _)
  obtain ⟨hSint, hQint, hQtime, hineq⟩ := hcompare x s hs
    (scalarCanonicalScalar hn) (fun t y => 2 * scalarCanonicalRicciSq hn t y)
    (scalarCanonicalScalar_continuousOn hn s)
    ((scalarCanonicalRicciSq_continuousOn hn s).const_mul 2)
    (fun t _ => metricScalar_smooth (scalarCanonicalMetric hn t)) hscalar hsource
    (fun t ht y => ⟨_, scalarCanonicalScalar_evolution hn ht y, le_refl _⟩)
  refine ⟨hSint, ?_, ?_, ?_⟩
  · filter_upwards [hQint] with t ht
    exact (integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) _).mp ht
  · simp_rw [integral_const_mul] at hQtime
    exact (integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) _).mp hQtime
  · simp_rw [integral_const_mul] at hineq
    simpa only [scalarCanonicalScalar, scalarCanonicalMetric,
      canonicalMetricFamily_zero] using hineq

/-- Package the generic analytic inputs into the scalar-stage interface. -/
theorem fixedModelKernelInputs_of_positiveSourceComparison
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hsource : PositiveSourceDuhamelComparisonStatement hn μ)
    (hmeas : KernelDefectTimeMeasurabilityStatement hn μ) :
    FixedModelKernelInputs hn μ :=
  ⟨hprob, nonnegativeHeatComparison_of_positiveSourceComparison hn μ hsource,
    scalarDuhamelStatement_of_positiveSourceComparison hn μ hsource, hmeas⟩

end RicciFlow.VolumeDichotomy
