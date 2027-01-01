/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.MovingVectorGradientNorm
import DifferentialGeometry.Analysis.Integration.Lp.Product

/-! # Joint spacetime realization of the actual moving covariant-gradient norm -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private lemma scalar_spacetime {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [SFinite ν]
    (f : Ω → Lp ℝ 2 ν) (hf : MemLp f 2 μ) :
    ∃ G : Lp ℝ 2 (μ.prod ν),
      (∀ᵐ r ∂μ, (fun x => G (r, x)) =ᵐ[ν] f r) ∧
      (∫ p, G p ^ 2 ∂μ.prod ν) = ∫ r, ‖f r‖ ^ 2 ∂μ := by
  let F := hf.toLp f
  let G := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) F
  refine ⟨G, ?_, ?_⟩
  · filter_upwards [Lp.uncurry_coeFn (𝕜 := ℝ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) F, hf.coeFn_toLp] with r hr hfr
    change F r = f r at hfr
    rw [hfr] at hr
    exact hr
  · have hG : (∫ p, G p ^ 2 ∂μ.prod ν) = ‖G‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hF : ‖F‖ ^ 2 = ∫ r, ‖f r‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with r hr
      rw [hr, real_inner_self_eq_norm_sq]
    exact hG.trans ((congrArg (fun a : ℝ => a ^ 2)
      ((Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).norm_map F)).trans hF)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Spacetime scalar density, with both reference and actual moving-volume slice identities. -/
def vectorMetricFamilyGradientSpacetimeContract
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (A : ℝ≥0) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K)
    (u : Ω → TensorH1Compl q 1 0)
    (G : Lp ℝ 2 (μ.prod (riemannianVolumeMeasure I M q))) : Prop :=
  let R := vectorMetricFamilyGradientNorm q g hb hA
  StronglyMeasurable (G : Ω × M → ℝ) ∧
  (∀ᵐ r ∂μ,
    ((fun x => G (r, x)) =ᵐ[riemannianVolumeMeasure I M q] R (τ r) (u r)) ∧
    ((fun x => G (r, x)) =ᵐ[riemannianVolumeMeasure I M (g (τ r))]
      (TensorPhysicalNorm.exists_unique_physical_tensor11_norm (g (τ r))).choose
        (tensorCovGradL2Compl (g (τ r)) 1 0
          (vectorH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property)
            (hA (τ r) (τ r).property) (u r))))) ∧
  (∀ᵐ p ∂μ.prod (riemannianVolumeMeasure I M q), 0 ≤ G p) ∧
  (∫ p, G p ^ 2 ∂μ.prod (riemannianVolumeMeasure I M q)) =
    ∫ r, ‖R (τ r) (u r)‖ ^ 2 ∂μ ∧
  (∫ p, G p ^ 2 ∂μ.prod (riemannianVolumeMeasure I M q)) ≤
    (A : ℝ) ^ 2 * ∫ r, ‖u r‖ ^ 2 ∂μ

open private scalarBack_ae volume_le from RicciFlow.Analysis.Sobolev.MovingVectorH1Length

private lemma gradient_norm_ae
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (t : K) (a : TensorH1Compl q 1 0) :
    vectorMetricFamilyGradientNorm q g hb hA t a =ᵐ[riemannianVolumeMeasure I M q]
      (TensorPhysicalNorm.exists_unique_physical_tensor11_norm (g t)).choose
        (tensorCovGradL2Compl (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)) :=
  scalarBack_ae q (g t) (hb t t.property) _

private lemma gradient_norm_nonneg
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (t : K) (a : TensorH1Compl q 1 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ vectorMetricFamilyGradientNorm q g hb hA t a x := by
  have hp := (TensorPhysicalNorm.exists_unique_physical_tensor11_norm (g t)).choose_spec.1.2.2.1
    (tensorCovGradL2Compl (g t) 1 0
      (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)) |>.2
  have hpq := (Measure.absolutelyContinuous_of_le_smul
    (volume_le (g t) q (metricUniformEquivalentOn_symm (hb t t.property)))).ae_le hp
  filter_upwards [gradient_norm_ae q g hb hA t a, hpq] with x hx hpos
  rw [hx]
  exact hpos

/-- Construct the unique spacetime L2 class of the actual moving gradient norm. -/
theorem exists_unique_vectorMetricFamilyGradientSpacetime
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {D : RealTimeInterval} {K : Set ℝ} {C B : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B) :
    ∃ A : ℝ≥0, 1 ≤ A ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K), Measurable τ →
        ∀ (u : Ω → TensorH1Compl q 1 0), MemLp u 2 μ →
          ∃! G : Lp ℝ 2 (μ.prod (riemannianVolumeMeasure I M q)),
            vectorMetricFamilyGradientSpacetimeContract q g hb hA A μ τ u G := by
  let : SigmaFinite (riemannianVolumeMeasure I M q) := riemannianVolumeMeasure_sigmaFinite q
  obtain ⟨A, hA₁, _hLip, htime⟩ :=
    (vectorMetricFamilyGradientNorm_continuous_memLp q g hg hKD hb hA).2
  refine ⟨A, hA₁, ?_⟩
  intro Ω _ μ τ hτ u hu
  let R := vectorMetricFamilyGradientNorm q g hb hA
  obtain ⟨hR, hbound⟩ := htime μ τ hτ u hu
  obtain ⟨G, hs, he⟩ := scalar_spacetime μ (riemannianVolumeMeasure I M q)
    (fun r => R (τ r) (u r)) hR
  have hpos : ∀ᵐ p ∂μ.prod (riemannianVolumeMeasure I M q), 0 ≤ G p := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le measurable_const (Lp.stronglyMeasurable G).measurable)).mpr
    filter_upwards [hs] with r hr
    filter_upwards [hr, gradient_norm_nonneg q g hb hA (τ r) (u r)] with x hx hnonneg
    rw [hx]
    exact hnonneg
  refine ⟨G, ⟨Lp.stronglyMeasurable G, ?_, hpos, he, he.le.trans hbound⟩, ?_⟩
  · filter_upwards [hs] with r hr
    refine ⟨hr, ?_⟩
    apply (Measure.absolutelyContinuous_of_le_smul
      (volume_le q (g (τ r)) (hb (τ r) (τ r).property))).ae_eq
    exact hr.trans (gradient_norm_ae q g hb hA (τ r) (u r))
  · intro G' hG'
    apply Lp.ext_curry
    filter_upwards [hG'.2.1, hs] with r hr hrG
    exact hr.1.trans hrG.symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
