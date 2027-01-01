/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
import DifferentialGeometry.Analysis.Elliptic.Poisson
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.WeightedDivergence
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Topology.Manifold.LocalExtrema
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
import Mathlib.Algebra.QuadraticDiscriminant

/-! Standalone companion to the mean scalar evolution calculation.
The book includes the local prerequisites below from their named proofs. -/

section

/-! # Matching a smooth metric to a prescribed volume -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open Set MeasureTheory DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Total Riemannian volume, as a real number. -/
def volume (g : SmoothRiemannianMetric I M) : ℝ :=
  (riemannianVolumeMeasure I M g).real univ

/-- The spatially averaged scalar curvature of the metric. -/
def averageScalar (g : SmoothRiemannianMetric I M) : ℝ :=
  (∫ x, metricScalarAt g x ∂riemannianVolumeMeasure I M g) / volume g

/-- The constant multiplying the metric to prescribe its total volume. -/
def factor (V₀ : ℝ) (g : SmoothRiemannianMetric I M) : ℝ :=
  (V₀ / volume g) ^ (2 / (Module.finrank ℝ E : ℝ))

theorem volume_pos [Nonempty M] (g : SmoothRiemannianMetric I M) : 0 < volume g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  exact measureReal_univ_pos

theorem factor_pos [Nonempty M] {V₀ : ℝ} (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) :
    0 < factor V₀ g :=
  Real.rpow_pos_of_pos (div_pos hV (volume_pos g)) _

/-- The homothetic metric with the prescribed total volume in positive dimension. -/
def metric [Nonempty M] (V₀ : ℝ) (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric I M :=
  scaleMetric (factor V₀ g) (factor_pos hV g) g

theorem volume_scale (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    volume (scaleMetric c hc g) = (Real.sqrt c) ^ Module.finrank ℝ E * volume g := by
  simp only [volume, Measure.real, volume_scale_apply c hc g, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Prescribing the volume by a single constant gives that exact volume. -/
theorem volume_metric [Nonempty M] (hdim : 0 < Module.finrank ℝ E)
    {V₀ : ℝ} (hV : 0 < V₀) (g : SmoothRiemannianMetric I M) : volume (metric V₀ hV g) = V₀ := by
  let n : ℝ := Module.finrank ℝ E
  have hn : n ≠ 0 := (Nat.cast_pos.mpr hdim).ne'
  have hq : 0 < V₀ / volume g := div_pos hV (volume_pos g)
  rw [metric, volume_scale, factor, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
  rw [show 2 / n * (1 / 2) * n = 1 by field_simp, Real.rpow_one]
  exact div_mul_cancel₀ _ (volume_pos g).ne'
-- End of volume_metric

/-- The volume factors in an average cancel, leaving the inverse metric scale. -/
theorem averageScalar_scale (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    averageScalar (scaleMetric c hc g) = c⁻¹ * averageScalar g := by
  let d := Module.finrank ℝ E
  have hf : (Real.sqrt c) ^ d ≠ 0 := (pow_pos (Real.sqrt_pos.mpr hc) _).ne'
  simp only [averageScalar, metricScalarAt_scaleMetric, volume_scale, volume_scaleMetric,
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul, integral_const_mul]
  field_simp [hf, d]
-- End of averageScalar_scale

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

section

/-!
# Actual Ricci-flow volume density and compact first variation

The fixed-reference density evolves by the scalar curvature of the actual
Levi-Civita metric. Compact integration uses the genuine Riemannian measure.
The metric PDE adapter needs regularity only on an open time neighborhood;
the structured solution corollary derives that regularity from `IsSolutionOn`.
All derivatives occur at regular, interior times. No orientation is needed.

The final corollary applies to the Riemannian measure of the entire compact
manifold for any boundaryless model, including a product model.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates MeasureTheory

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual fixed-reference volume density of an actual Ricci-flow solution. -/
theorem hasDerivAt_riemannianVolumeDensity_of_isSolutionOn [SigmaCompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun s => riemannianVolumeDensity q (S.base.metric s) x)
      (-S.scalar t x * riemannianVolumeDensity q (S.base.metric t) x) t := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  have hd := hasDerivAt_chartDensity_of_isSolutionOn S hS ht x hx
  have heq (s : ℝ) : riemannianVolumeDensity q (S.base.metric s) x =
      chartDensity (S.base.metric s) x x / chartDensity q x x :=
    riemannianVolumeDensity_apply_of_mem_chart_source q (S.base.metric s) x
      (mem_chart_source H x)
  simp only [heq]
  exact (hd.div_const (chartDensity q x x)).congr_deriv (by ring)

-- End of hasDerivAt_riemannianVolumeDensity_of_isSolutionOn

/-- Actual local Ricci metric PDE supplies the scalar term in compact first variation. -/
theorem hasDerivAt_riemannianIntegral_of_ricciFlow [I.Boundaryless] [CompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {f : ℝ → M → ℝ} {U : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (ht : t ∈ U)
    (hg : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hpde : ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) t) :
    HasDerivAt (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (g s))
      (∫ x, deriv (fun s => f s x) t - metricScalarAt (g t) x * f t x
        ∂riemannianVolumeMeasure I M (g t)) t := by
  have h := first_var_joint hU ht hg hf
  apply h.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde x]
  ring

/-- The structured actual solution supplies both metric regularity and the PDE. -/
theorem hasDerivAt_riemannianIntegral_of_isSolutionOn [I.Boundaryless] [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {f : ℝ → M → ℝ} {U : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (hUD : U ⊆ D.regular) (ht : t ∈ U)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) :
    HasDerivAt (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I M (S.base.metric s))
      (∫ x, deriv (fun s => f s x) t - S.scalar t x * f t x
        ∂riemannianVolumeMeasure I M (S.base.metric t)) t := by
  apply hasDerivAt_riemannianIntegral_of_ricciFlow hU ht
    (fun α i j => MetricFamilySmoothOn.chartGramMatrix_contDiffOn
      (G := S.family) hS.smoothMetric hUD α i j) hf
  intro x v w
  simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
    metricDerivAt S hS ⟨t, hUD ht⟩ x v w

-- End of hasDerivAt_riemannianIntegral_of_isSolutionOn

/-- The actual total Riemannian volume has derivative minus the integral of
scalar curvature. This applies to arbitrary real finite-dimensional models. -/
theorem hasDerivAt_real_volume_of_ricci_flow [I.Boundaryless] [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (fun s => (riemannianVolumeMeasure I M (S.base.metric s)).real univ)
      (-(∫ x, S.scalar t x ∂riemannianVolumeMeasure I M (S.base.metric t))) t := by
  have h := hasDerivAt_riemannianIntegral_of_isSolutionOn S hS D.regular_isOpen Subset.rfl ht
    (f := fun _ _ => (1 : ℝ)) contMDiffOn_const
  simpa only [deriv_const, zero_sub, mul_one, integral_neg, integral_const,
    Measure.restrict_univ, smul_eq_mul, Measure.real_def] using h
-- End of hasDerivAt_real_volume_of_ricci_flow

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # The volume-normalized Ricci equation on a fixed pair of vectors -/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open Set MeasureTheory DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [Nonempty M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Differentiating the volume factor along ordinary Ricci flow gives
a′ = (2/n) a times the spatial average of the original scalar curvature. -/
theorem factor_hasDerivAt (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {V₀ s : ℝ} (hV : 0 < V₀) (hs : s ∈ D.regular) :
    HasDerivAt (fun r => factor V₀ (S.base.metric r))
      ((2 / (Module.finrank ℝ E : ℝ)) * factor V₀ (S.base.metric s) *
        averageScalar (S.base.metric s)) s := by
  let V (r : ℝ) := volume (S.base.metric r)
  let avg := averageScalar (S.base.metric s)
  let e : ℝ := 2 / (Module.finrank ℝ E : ℝ)
  have hv : 0 < V s := volume_pos _
  have hvol : HasDerivAt V (-avg * V s) s := by
    have h := hasDerivAt_real_volume_of_ricci_flow S hS hs
    apply h.congr_deriv
    dsimp only [avg, averageScalar, V]
    change -(∫ x, S.scalar s x ∂_) = -((∫ x, S.scalar s x ∂_) / volume _) * volume _
    rw [neg_mul, div_mul_cancel₀ _ hv.ne']
  have hq : HasDerivAt (fun r => V₀ / V r) ((V₀ / V s) * avg) s := by
    apply ((hasDerivAt_const s V₀).div hvol hv.ne').congr_deriv
    field_simp [hv.ne']
    ring
  have hpos : 0 < V₀ / V s := div_pos hV hv
  have hpow := hq.rpow_const (p := e) (Or.inl hpos.ne')
  apply hpow.congr_deriv
  change V₀ / V s * avg * e * (V₀ / V s) ^ (e - 1) = e * (V₀ / V s) ^ e * avg
  rw [Real.rpow_sub hpos, Real.rpow_one]
  field_simp [hpos.ne']
-- End of factor_hasDerivAt

/-- In normalized time the metric has constant prescribed volume and
its velocity is −2 Ric + (2/n) times its own mean scalar curvature times
the metric. The inverse clock is evaluated at any regular observation. -/
theorem normalized_metric_hasDerivAt (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {V₀ s τ : ℝ} (hV : 0 < V₀) (hs : s ∈ D.regular)
    {θ : ℝ → ℝ} (hθs : θ τ = s)
    (hθ : HasDerivAt θ (factor V₀ (S.base.metric s))⁻¹ τ) (x : M) (v w : TangentSpace I x) :
    let g := metric V₀ hV (S.base.metric s)
    HasDerivAt (fun r => (metric V₀ hV (S.base.metric (θ r))).inner x v w)
      (-2 * metricRicciAt g x (vec2 v w) +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalar g * g.inner x v w) τ := by
  let g := S.base.metric s
  let a := factor V₀ g
  have ha : 0 < a := factor_pos hV g
  have hf := factor_hasDerivAt S hS hV hs
  have hg : HasDerivAt (fun r => (S.base.metric r).inner x v w)
      (-2 * metricRicciAt g x (vec2 v w)) s :=
    (hS.equation ⟨s, hs⟩ x v w).hasDerivAt (D.regular_mem_nhds hs)
  have hder : HasDerivAt (fun r => factor V₀ (S.base.metric r) * (S.base.metric r).inner x v w)
      ((2 / (Module.finrank ℝ E : ℝ)) * a * averageScalar g * g.inner x v w +
        a * (-2 * metricRicciAt g x (vec2 v w))) (θ τ) := by
    rw [hθs]
    exact hf.mul hg
  refine (hder.comp τ hθ).congr_deriv ?_
  simp only [metric, metricRicciAt_scaleMetric, averageScalar_scale, scaleMetric_inner]
  change ((2 / (Module.finrank ℝ E : ℝ)) * a * averageScalar g * g.inner x v w +
    a * (-2 * metricRicciAt g x (vec2 v w))) * a⁻¹ =
    -2 * metricRicciAt g x (vec2 v w) +
      (2 / (Module.finrank ℝ E : ℝ)) * (a⁻¹ * averageScalar g) * (a * g.inner x v w)
  field_simp [ha.ne']
  ring
-- End of normalized_metric_hasDerivAt

end DifferentialGeometry.PDE.RicciFlow.VolumeNormalization

end

end

/-! # Scalar curvature, its integral, and the second time derivative of volume -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.ScalarAndVolumeEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar curvature at a fixed point has ordinary time derivative
Laplacian plus twice the squared norm of the covariant Ricci tensor. -/
theorem scalar_hasDerivAt_heat_reaction (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun s => S.scalar s x)
      (laplacianAt (flowG S) t (S.scalar t) x + 2 * ricciNorm S t x) t := by
  exact (scalar_curvature_evolution S hS ⟨t,ht⟩ x).hasDerivAt (D.regular_mem_nhds ht)
-- End of scalar_hasDerivAt_heat_reaction

/-- The ordinary time derivative in the one fixed coordinate frame at x.
The two Ricci reactions use that frame's actual inverse metric. -/
theorem covariant_ricci_hasDerivAt_heat_reaction (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) (x : M)
    (i j : CoordinateIdx (𝕜 := ℝ) E) :
    let b := coordinateFrameAt (I := I) x
    let inv := coordInv S x
    HasDerivAt (fun s => ricciCompInFrame S b s x i j)
      (coordRoughRic S x (coordNab2Ric S x) t x i j -
       2 * rmRicciContractionCompInFrame S S.base.rm04 inv b t x i j -
       2 * ricciQuadraticCompInFrame S inv b t x i j) t := by
  exact (coordRicciEvolution S hS x ⟨t,ht⟩ i j).hasDerivAt (D.regular_mem_nhds ht)
-- End of covariant_ricci_hasDerivAt_heat_reaction

variable [CompactSpace M]

/-- The precise reaction remaining after the Laplacian integrates to zero on
a compact boundaryless manifold with its evolving Riemannian measure. -/
theorem integrated_scalar_hasDerivAt (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (fun s => ∫ x, S.scalar s x ∂riemannianVolumeMeasure I M (S.base.metric s))
      (∫ x, 2 * ricciNorm S t x - (S.scalar t x) ^ 2
        ∂riemannianVolumeMeasure I M (S.base.metric t)) t := by
  let g := S.base.metric t
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hR : ContMDiff I 𝓘(ℝ) ∞ (S.scalar t) := metricScalar_smooth g
  let L := ΔG g ⟨S.scalar t,hR⟩
  let F := fun x => 2 * ricciNorm S t x - (S.scalar t x) ^ 2
  have hz : ∫ x, L x ∂μ = 0 := laplacian_integral_eq_zero g hR
  have hL : Integrable L μ := (Δ_g_contMDiff g _).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hn : Continuous (ricciNorm S t) := by
    change Continuous (fun x : M => normSq0S g x 2 (metricRicci g x))
    exact (DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hFcont : Continuous F := (hn.const_mul 2).sub (hR.continuous.pow 2)
  have hF : Integrable F μ := hFcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h := hasDerivAt_riemannianIntegral_of_isSolutionOn S hS D.regular_isOpen Subset.rfl ht
    (scalar_joint S hS)
  apply h.congr_deriv
  calc
    _ = ∫ x, L x + F x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [(scalar_hasDerivAt_heat_reaction S hS ht x).deriv,
        laplacianAt_eq_delta (flowG S) t hR rfl x]
      dsimp only [L,F,g,flowG]
      ring
    _ = _ := by rw [integral_add hL hF, hz, zero_add]
-- End of integrated_scalar_hasDerivAt

end RicciFlow.ScalarAndVolumeEvolution
end

section
/-! # Contracted Bianchi and the gradient of the trace-free Ricci tensor -/

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open Curvature Connection Operator
open scoped _root_.Manifold ContDiff

namespace RicciFlow.TraceFreeRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In an orthonormal basis, tracing the first two slots sums their diagonal. -/
theorem trace_eq_sum_diagonal {s : ℕ} (g : SmoothRiemannianMetric I M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (S : Tensor0SSpace (s + 2) I x) (v : Fin s → TangentSpace I x) :
    metricTraceFirstTwo0SAt g S v = ∑ i, S (metricTraceInput (b i) (b i) v) := by
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hb)]
  unfold metricTrace0S2InBasis
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i, identityInvMetric_apply_self, one_mul]
  · intro j _ hji
    rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne hji.symm, zero_mul]
  · simp

/-- The Hilbert–Schmidt norm squared of a trace costs at most the dimension,
independently of the rank of the remaining tensor. -/
theorem normSq_trace_le_finrank_mul {s : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (S : Tensor0SSpace (s + 2) I x) :
    normSq0S g x s (metricTraceFirstTwo0STensor g S) ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x (s + 2) S := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  let ι := Fin (Module.finrank ℝ (TangentSpace I x))
  let d : ℝ := Module.finrank ℝ E
  let c := fun (i j : ι) (a : Fin s → ι) => S (metricTraceInput (b i) (b j) (fun k => b (a k)))
  have hs : normSq0S g x (s + 2) S = ∑ i : ι, ∑ j : ι, ∑ a : Fin s → ι, c i j a ^ 2 := by
    rw [normSq0S_identity_eq_sum_sq g x _ b (metricInverseInBasis_of_orthonormal g b hb),
      sum_fin_succ_fun (s + 1)]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_fin_succ_fun s]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    rw [component0S_apply]
    dsimp only [c]
    congr 1
    funext k
    exact Fin.cases rfl (fun m => Fin.cases rfl (fun _ => rfl) m) k
  have hcs (a : Fin s → ι) : (∑ i : ι, c i i a) ^ 2 ≤ d * ∑ i : ι, c i i a ^ 2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => c i i a)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, d, ι] using! hh
  rw [hs, normSq0S_identity_eq_sum_sq g x s b (metricInverseInBasis_of_orthonormal g b hb)]
  calc
    _ = ∑ a : Fin s → ι, (∑ i : ι, c i i a) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [component0S_apply, metricTraceFirstTwo0STensor_apply, trace_eq_sum_diagonal g b hb]
    _ ≤ ∑ a : Fin s → ι, d * ∑ i : ι, c i i a ^ 2 := Finset.sum_le_sum fun a _ => hcs a
    _ = d * ∑ i : ι, ∑ a : Fin s → ι, c i i a ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum (f := fun j : ι => ∑ a : Fin s → ι, c i j a ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
-- End of normSq_trace_le_finrank_mul

variable [CompleteSpace E] [T2Space M]

/-- The trace-free Ricci tensor in dimension three as a smooth covariant
two-tensor field. The factor is fixed at one third. -/
noncomputable def field (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  metricRicci g - (1 / 3 : ℝ) •
    tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g)

theorem field_apply (g : SmoothRiemannianMetric I M) (x : M) :
    field g x = metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x := by
  simp only [field, ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_smul,
    Pi.smul_apply, metricRicci_apply, tensor0SField_smulByFun_apply, smul_smul]
  ring_nf

private theorem derivative_scalar_metric (g : SmoothRiemannianMetric I M) :
    covStep g 2 (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g)) =
      MultilinearSection.product (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
        (duSec (metricScalarAt g) (metricScalar_smooth g)) (metricTensorField g) := by
  apply Tensor0SBundle.totalNabla0SRealizes_unique
    (PDE.RicciFlow.iterCov_realizes g _ 0)
  apply nabla_smul_metric (leviCivitaConnectionOfMetric g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) (metricScalarAt g) (metricScalar_smooth g)
  intro p v
  rw [duSec_apply, differential1FormFun_apply_eq_mvfderiv]

private theorem derivative_scalar_metric_component (g : SmoothRiemannianMetric I M) (x : M)
    (u v w : TangentSpace I x) :
    covStep g 2 (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g))
      x (vec3 u v w) =
    differential1FormFun (I := I) (metricScalarAt g) x (fun _ : Fin 1 => u) * g.inner x v w := by
  rw [derivative_scalar_metric]
  change Bundle.continuousMultilinearMap.productFun
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x
      ((duSec (metricScalarAt g) (metricScalar_smooth g)) x))
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x (metricTensorField g x)) (vec3 u v w) = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1

/-- Contracted Bianchi in the trace-free form used on a three-dimensional
record slice. The Ricci differential and metric compatibility are derived for
the given metric. The formula with the fixed one-third coefficient in fact
holds independently of its dimension. -/
theorem differential_eq_six_trace (g : SmoothRiemannianMetric I M) (x : M) :
    differential1FormFun (I := I) (metricScalarAt g) x =
      (6 : ℝ) • metricTraceFirstTwo0STensor g (covStep g 2 (field g) x) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  apply ContinuousMultilinearMap.ext
  intro v
  let dR := differential1FormFun (I := I) (metricScalarAt g) x
  have hals (i) : metricTraceFirstTwo0SAt g (covStep g 2 (field g) x) (fun _ : Fin 1 => b i) =
      (1 / 6 : ℝ) * dR (fun _ : Fin 1 => b i) := by
    have hRic := metricRicci_divergence g x (b i)
    rw [trace_eq_sum_diagonal g b hb] at hRic
    rw [field, covStep_sub, covStep_smul, ContMDiffSection.coe_sub, Pi.sub_apply,
      ContMDiffSection.coe_smul, Pi.smul_apply, trace_eq_sum_diagonal g b hb]
    simp only [Tensor.RicciIdentity.metricTraceInput_one_eq_vec3] at hRic ⊢
    simp only [_root_.sub_apply, _root_.smul_apply,
      smul_eq_mul, derivative_scalar_metric_component g, hb, Finset.sum_sub_distrib]
    have hdiag : (∑ j, (1 / 3 : ℝ) *
        (dR (fun _ : Fin 1 => b j) * (if j = i then 1 else 0))) =
        (1 / 3 : ℝ) * dR (fun _ : Fin 1 => b i) := by simp
    change (∑ j, metricNablaRic g x (vec3 (b j) (b j) (b i))) - _ = _
    rw [hdiag, hRic]
    dsimp only [dR]
    ring
  have hlin (w : TangentSpace I x) :
      metricTraceFirstTwo0SAt g (covStep g 2 (field g) x) (fun _ : Fin 1 => w) =
        (1 / 6 : ℝ) * dR (fun _ : Fin 1 => w) := by
    let e := continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ
    have he := b.ext (f₂ := ((1 / 6 : ℝ) • e dR).toLinearMap)
      (f₁ := (e (metricTraceFirstTwo0STensor g (covStep g 2 (field g) x))).toLinearMap)
      (fun i => by
        change metricTraceFirstTwo0STensor _ _ _ = (1 / 6 : ℝ) * dR _
        rw [metricTraceFirstTwo0STensor_apply]
        exact hals i)
    rw [← metricTraceFirstTwo0STensor_apply]
    exact LinearMap.congr_fun he w
  have hv : v = fun _ : Fin 1 => v 0 := by funext i; fin_cases i; rfl
  rw [hv]
  change dR (fun _ : Fin 1 => v 0) =
    6 * metricTraceFirstTwo0STensor g (covStep g 2 (field g) x) (fun _ : Fin 1 => v 0)
  rw [metricTraceFirstTwo0STensor_apply, hlin]
  ring
-- End of differential_eq_six_trace

/-- The pointwise scalar-gradient estimate obtained by tracing the first two
slots of the derivative of the trace-free Ricci tensor. -/
theorem differential_norm_le (g : SmoothRiemannianMetric I M) (x : M) :
    √(normSq0S g x 1 (differential1FormFun (I := I) (metricScalarAt g) x)) ≤
      6 * √(Module.finrank ℝ E : ℝ) * √(normSq0S g x 3 (covStep g 2 (field g) x)) := by
  rw [differential_eq_six_trace, normSq0S_smul]
  have hh := Real.sqrt_le_sqrt (normSq_trace_le_finrank_mul g x (covStep g 2 (field g) x))
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hh
  rw [Real.sqrt_mul (by norm_num)]
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6), mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)
-- End of differential_norm_le

end RicciFlow.TraceFreeRicci
end

section
/-! # The three-dimensional almost-Schur inequality of De Lellis and Topping -/

noncomputable section

open Bundle Filter MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open DifferentialGeometry.PDE.RicciFlow
open _root_.RicciFlow.TraceFreeRicci
open scoped _root_.Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature.AlmostSchur

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [NeZero (Module.finrank ℝ E)]

/-- The scalar oscillation has a unique mean-zero smooth Poisson potential. -/
theorem existsUnique_scalar_poisson (g : SmoothRiemannianMetric I M) :
    ∃! f : C^∞⟮I, M; ℝ⟯, (∫ x, f x ∂riemannianVolumeMeasure I M g) = 0 ∧
      ∀ x : M, ΔG g f x = metricScalarAt g x - averageScalar g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let q : C^∞⟮I, M; ℝ⟯ := ⟨fun x => metricScalarAt g x - averageScalar g,
    (metricScalar_smooth g).sub contMDiff_const⟩
  change ∃! f : C^∞⟮I, M; ℝ⟯, (∫ x, f x ∂μ) = 0 ∧ ∀ x : M, ΔG g f x = q x
  apply Analysis.Laplacian.existsUnique_meanZero_smooth_poisson
  change (∫ x, metricScalarAt g x - averageScalar g ∂μ) = 0
  have hri : Integrable (metricScalarAt g) μ :=
    (metricScalar_smooth g).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hri (integrable_const _), integral_const, smul_eq_mul]
  change _ - volume g * ((∫ x, metricScalarAt g x ∂μ) / volume g) = 0
  field_simp [(volume_pos g).ne']
  ring
-- End of existsUnique_scalar_poisson

omit [CompleteSpace E] [ConnectedSpace M] in
private theorem closed_tensor_green (g : SmoothRiemannianMetric I M) {s : ℕ}
    (U : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (V : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 1)) :
    (∫ x, inner0S g x s (covDiv0SField g V x) (U x) ∂riemannianVolumeMeasure I M g) =
      -(∫ x, inner0S g x (s + 1) (metricNabla0S g U x) (V x) ∂riemannianVolumeMeasure I M g) := by
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨fun _ => 1, contMDiff_const⟩
  have h := integral_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport g s χ
    (HasCompactSupport.of_compactSpace _) U V
  have hz (x : M) : mvfderiv (I := I) (χ : M → ℝ) x = 0 := by
    simp [χ, mvfderiv]
  simpa [χ, hz, mvfderiv, inner0S, MetricFiberData.inner] using h

omit [ConnectedSpace M] in
/-- For every smooth test potential, the two integrations by parts convert
the Ricci-defect/Hessian pairing to a scalar/Laplacian pairing. -/
theorem integrated_bianchi_hessian (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    (∫ x, metricScalarAt g x * ΔG g f x ∂riemannianVolumeMeasure I M g) =
      6 * ∫ x, inner0S g x 2
        (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x) (field g x)
        ∂riemannianVolumeMeasure I M g := by
  have hd (x : M) : differential1FormFun (I := I) (metricScalarAt g) x =
      (6 : ℝ) • covDiv0SField g (field g) x := by
    exact differential_eq_six_trace g x
  have hp (x : M) : g.inner x (gradG g ⟨_, metricScalar_smooth g⟩ x) (gradG g f x) =
      6 * inner0S g x 1 (covDiv0SField g (field g) x) (duSec (I := I) f f.contMDiff x) := by
    change g.inner x (gradientFun g (metricScalarAt g) x) (gradientFun g f x) = _
    rw [← inner0S_differential1FormFun_pair_eq_grad_inner g (metricScalarAt g) f x,
      hd, inner0S_smul_left]
    rfl
  have h1 := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
    (metricScalar_smooth g) f.contMDiff (HasCompactSupport.of_compactSpace _)
  have hpp := integral_congr_ae (μ := riemannianVolumeMeasure I M g) (Eventually.of_forall hp)
  rw [integral_const_mul, closed_tensor_green] at hpp
  change (∫ x, g.inner x (gradG g ⟨_, metricScalar_smooth g⟩ x) (gradG g f x)
    ∂riemannianVolumeMeasure I M g) = -(∫ x, metricScalarAt g x * ΔG g f x
      ∂riemannianVolumeMeasure I M g) at h1
  rw [h1] at hpp
  change -_ = 6 * -(∫ x, inner0S g x 2
    (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x) (field g x)
    ∂riemannianVolumeMeasure I M g) at hpp
  linarith
-- End of integrated_bianchi_hessian

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
/-- Integrated Bochner on a closed slice. Each term uses the metric Hessian,
the scalar Laplacian and the Ricci curvature evaluated on the actual gradient. -/
theorem integrated_bochner (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x) ∂μ) +
      (∫ x, metricRicciAt g x (vec2 (gradG g f x) (gradG g f x)) ∂μ) =
        ∫ x, (ΔG g f x) ^ 2 ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let n : C^∞⟮I, M; ℝ⟯ := ⟨normGradSqFun g f, normGradSqFun_contMDiff g f.contMDiff⟩
  let d : C^∞⟮I, M; ℝ⟯ := ⟨ΔG g f, Δ_g_contMDiff g f⟩
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff
  let h := fun x => normSq0S g x 2 (Hf x)
  let b := fun x => metricRicciAt g x (vec2 (gradG g f x) (gradG g f x))
  let p := fun x => g.inner x (gradG g d x) (gradG g f x)
  have hl : (∫ x, ΔG g n x ∂μ) = 0 := laplacian_integral_eq_zero g n.contMDiff
  have hp : (∫ x, p x ∂μ) = -(∫ x, (ΔG g f x) ^ 2 ∂μ) := by
    have h := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      g d.contMDiff f.contMDiff (HasCompactSupport.of_compactSpace _)
    change (∫ x, p x ∂μ) = -(∫ x, ΔG g f x * ΔG g f x ∂μ) at h
    simpa only [pow_two] using h
  have hΔ : laplacian (metricCov g) g f = (d : M → ℝ) :=
    funext (laplacian_levi_eq g f.contMDiff)
  have hb (x : M) : h x + b x = (1 / 2 : ℝ) * ΔG g n x - p x := by
    have hbo := laplacian_gradient_norm_sq_eq g f.contMDiff x
    rw [hΔ] at hbo
    change laplacian (metricCov g) g n x = 2 * h x + 2 * b x +
      2 * g.inner x (gradG g f x) (gradG g d x) at hbo
    have hn : laplacian (metricCov g) g n x = ΔG g n x := laplacian_levi_eq g n.contMDiff x
    rw [hn, g.symm x (gradG g f x) (gradG g d x)] at hbo
    dsimp only [p]
    linarith
  have hh : Integrable h μ := (inner0S_contMDiff g Hf Hf).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hL : Integrable (fun x => ΔG g n x) μ :=
    (Δ_g_contMDiff g n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpi : Integrable p μ := by
    have hsame (x : M) : inner0S g x 1 (duSec (I := I) d d.contMDiff x)
        (duSec (I := I) f f.contMDiff x) = p x :=
      inner0S_differential1FormFun_pair_eq_grad_inner g d f x
    have hc := (inner0S_contMDiff g (duSec d d.contMDiff) (duSec f f.contMDiff)).continuous
    exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
      (Eventually.of_forall hsame)
  have hbi : Integrable b μ := by
    apply (((hL.const_mul (1 / 2 : ℝ)).sub hpi).sub hh).congr
    exact Eventually.of_forall fun x => (eq_sub_of_add_eq' (hb x)).symm
  have he := integral_congr_ae (μ := μ) (Eventually.of_forall hb)
  rw [integral_add hh hbi, integral_sub (hL.const_mul _) hpi, integral_const_mul, hl, hp] at he
  change (∫ x, h x ∂μ) + (∫ x, b x ∂μ) = ∫ x, (ΔG g f x) ^ 2 ∂μ
  linarith
-- End of integrated_bochner

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [CompactSpace M] in
private theorem metric_trace_hessian (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    metricTracePair0SAt g (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x) =
      ΔG g f x := by
  have h := (scalarLap_smooth (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) (x := x) f f.contMDiff).eq_trace
  exact h.symm.trans (laplacian_levi_eq g f.contMDiff x)

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
/-- The integrated Bochner identity with the trace removed from the Hessian.
In dimension n the exact coefficient is 1−1/n. -/
theorem integrated_traceFree_hessian (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hn : 0 < Module.finrank ℝ E) :
    let n : ℝ := Module.finrank ℝ E
    let μ := riemannianVolumeMeasure I M g
    (∫ x, normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x -
        ((ΔG g f x) / n) • metricTensor0S g x) ∂μ) +
      (∫ x, metricRicciAt g x (vec2 (gradG g f x) (gradG g f x)) ∂μ) =
        (1 - 1/n) * ∫ x, (ΔG g f x) ^ 2 ∂μ := by
  let n : ℝ := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff
  have hn' : n ≠ 0 := by dsimp only [n]; exact_mod_cast hn.ne'
  have he (x : M) : normSq0S g x 2 (Hf x - (ΔG g f x / n) • metricTensor0S g x) =
      normSq0S g x 2 (Hf x) - (ΔG g f x) ^ 2 / n := by
    rw [normSq0S_sub_smul_metricTensor0S, metric_trace_hessian]
    change _ - 2 * (_ / n) * _ + (_ / n) ^ 2 * n = _
    field_simp
    ring
  have hh : Integrable (fun x => normSq0S g x 2 (Hf x)) μ :=
    (inner0S_contMDiff g Hf Hf).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd : Integrable (fun x => (ΔG g f x) ^ 2) μ :=
    ((Δ_g_contMDiff g f).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI := integral_congr_ae (μ := μ) (Eventually.of_forall he)
  rw [integral_sub hh (hd.div_const n), integral_div] at hI
  have hb := integrated_bochner g f
  change (∫ x, normSq0S g x 2 (Hf x) ∂μ) + _ = ∫ x, (ΔG g f x) ^ 2 ∂μ at hb
  dsimp only
  change (∫ x, normSq0S g x 2 (Hf x - (ΔG g f x / n) • metricTensor0S g x) ∂μ) + _ = _
  rw [hI]
  calc
    _ = (∫ x, (ΔG g f x) ^ 2 ∂μ) - (∫ x, (ΔG g f x) ^ 2 ∂μ) / n := by linarith [hb]
    _ = _ := by ring
-- End of integrated_traceFree_hessian

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [CompactSpace M] in
private theorem tracefree_square_bound (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x
    (ΔG g f x) ^ 2 / 3 + 8 * inner0S g x 2 Hf (field g x) ≤
      normSq0S g x 2 Hf + 16 * normSq0S g x 2 (field g x) := by
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff x
  let G := metricTensor0S g x
  let E₀ := field g x
  let d := ΔG g f x
  have hH : metricTracePair0SAt g Hf = d := by
    exact metric_trace_hessian g f x
  have hG : inner0S g x 2 G G = 3 := by
    change metricTracePair0SAt g (metricTensor0S g x) = 3
    rw [metricTracePair0SAt_metric, hdim]
    norm_num
  have hE : inner0S g x 2 G E₀ = 0 := by
    change inner0S g x 2 G (field g x) = 0
    rw [field_apply, inner0S_sub_right, inner0S_smul_right]
    change metricScalarAt g x - (metricScalarAt g x / 3) * inner0S g x 2 G G = 0
    rw [hG]
    ring
  have hs := normSq0S_nonneg g x 2 (Hf - (d / 3) • G - (4 : ℝ) • E₀)
  rw [normSq0S_sub, normSq0S_sub_smul_metricTensor0S, hH, hdim, inner0S_smul_right,
    inner0S_sub_left, inner0S_smul_left, hE, Tensor0SBundle.normSq0S_smul] at hs
  change d ^ 2 / 3 + 8 * inner0S g x 2 Hf E₀ ≤ normSq0S g x 2 Hf + 16 * normSq0S g x 2 E₀
  norm_num at hs
  simp only [normSq0S_eq_inner]
  linarith only [hs]

omit [NeZero (Module.finrank ℝ E)] in
/-- De Lellis–Topping almost-Schur inequality, in dimension three, for the
Riemannian volume and the actual trace-free Ricci tensor on a closed metric. -/
theorem scalar_variance_le_twenty_four (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ metricRicciAt g x (vec2 v v)) :
    (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      24 * ∫ x, normSq0S g x 2 (field g x) ∂riemannianVolumeMeasure I M g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  obtain ⟨f, ⟨_, hf⟩, _⟩ := existsUnique_scalar_poisson g
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff
  let E₀ := field g
  let d := ΔG g f
  have hd : Integrable d μ := (Δ_g_contMDiff g f).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hd₂ : Integrable (fun x => d x ^ 2) μ :=
    ((Δ_g_contMDiff g f).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (U V : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) :
      Integrable (fun x => inner0S g x 2 (U x) (V x)) μ :=
    (inner0S_contMDiff g U V).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hμd : (∫ x, d x ∂μ) = 0 := laplacian_integral_eq_zero g f.contMDiff
  have hm (x : M) : metricScalarAt g x * d x = d x ^ 2 + averageScalar g * d x := by
    have hx : d x = metricScalarAt g x - averageScalar g := hf x
    rw [hx]
    ring
  have hR := integral_congr_ae (μ := μ) (Eventually.of_forall hm)
  rw [integral_add hd₂ (hd.const_mul _), integral_const_mul, hμd, mul_zero, add_zero] at hR
  have hpair := integrated_bianchi_hessian g f
  change (∫ x, metricScalarAt g x * d x ∂μ) =
    6 * ∫ x, inner0S g x 2 (Hf x) (E₀ x) ∂μ at hpair
  rw [hR] at hpair
  have hB := integrated_bochner g f
  have hsign : 0 ≤ ∫ x, metricRicciAt g x (vec2 (gradG g f x) (gradG g f x)) ∂μ :=
    integral_nonneg (fun x => hRic x _)
  have hnorm : (∫ x, normSq0S g x 2 (Hf x) ∂μ) ≤ ∫ x, d x ^ 2 ∂μ := by
    change (∫ x, normSq0S g x 2 (Hf x) ∂μ) + _ = ∫ x, d x ^ 2 ∂μ at hB
    linarith
  have hi := integral_mono ((hd₂.div_const 3).add ((he Hf E₀).const_mul 8))
    ((he Hf Hf).add ((he E₀ E₀).const_mul 16)) (tracefree_square_bound g hdim f)
  simp only [Pi.add_apply] at hi
  rw [integral_add (hd₂.div_const 3) ((he Hf E₀).const_mul _), integral_div,
    integral_const_mul, integral_add (he Hf Hf) ((he E₀ E₀).const_mul _), integral_const_mul] at hi
  change (∫ x, d x ^ 2 ∂μ) / 3 + 8 * (∫ x, inner0S g x 2 (Hf x) (E₀ x) ∂μ) ≤
    (∫ x, normSq0S g x 2 (Hf x) ∂μ) + 16 * ∫ x, normSq0S g x 2 (E₀ x) ∂μ at hi
  have hvariance : (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂μ) = ∫ x, d x ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => congrArg (fun z : ℝ => z ^ 2) (hf x).symm)
  change (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂μ) ≤
    24 * ∫ x, normSq0S g x 2 (E₀ x) ∂μ
  rw [hvariance]
  linarith
-- End of scalar_variance_le_twenty_four

end DifferentialGeometry.Geometry.Curvature.AlmostSchur

end
end

section
/-! # Sectional curvature and trace-free Ricci in dimension three

An orthonormal three-frame specifies both the plane and its unit normal. All
quantities use the same metric at the same point.
-/

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Riemannian Connection Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Removing the scalar part of Ricci subtracts one third of the squared scalar
curvature from its squared Hilbert–Schmidt norm in dimension three. -/
theorem normSq_traceFreeRicci_eq_in_dimension_three
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    normSq0S g x 2 (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) =
      normSq0S g x 2 (metricRicciAt g x) - (metricScalarAt g x) ^ 2 / 3 := by
  have hdim' : Module.finrank ℝ E = 3 := hdim
  change normSq0S g x 2
    (metricRicciAt g x - (metricScalarAt g x / 3) • Operator.metricTensor0S g x) = _
  rw [normSq0S_sub_smul_metricTensor0S, hdim', ← metricScalarAt_def]
  push_cast
  ring


end DifferentialGeometry.Geometry.Curvature.DimensionThree
end

/-! # Change of the mean scalar curvature along volume-normalized Ricci flow -/

noncomputable section

open Bundle Filter MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.VolumeNormalization
open RicciFlow.TraceFreeRicci RicciFlow.ScalarAndVolumeEvolution
open scoped Manifold ContDiff Topology

namespace RicciFlow.NormalizedMean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Mean squared norm of Ricci minus one third of the scalar times the metric. -/
def meanTraceFreeSq (g : SmoothRiemannianMetric I M) : ℝ :=
  (∫ x, normSq0S g x 2 (field g x) ∂riemannianVolumeMeasure I M g) / volume g

/-- Mean squared deviation of the scalar curvature from its own volume average. -/
def scalarVariance (g : SmoothRiemannianMetric I M) : ℝ :=
  (∫ x, (metricScalarAt g x - averageScalar g) ^ 2 ∂riemannianVolumeMeasure I M g) / volume g

omit [I.Boundaryless] in
private theorem ordinary_reaction_integral (S : SolutionOn (I := I) (M := M) D)
    (s : ℝ) (hdim : Module.finrank ℝ E = 3) :
    let g := S.base.metric s
    (∫ x, 2 * ricciNorm S s x - (S.scalar s x) ^ 2 ∂riemannianVolumeMeasure I M g) / volume g =
      2 * meanTraceFreeSq g - scalarVariance g / 3 - (averageScalar g) ^ 2 / 3 := by
  let g := S.base.metric s
  let μ := riemannianVolumeMeasure I M g
  let R := metricScalarAt g
  let r := averageScalar g
  let D₀ := fun x => normSq0S g x 2 (field g x)
  let V := volume g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hV : V ≠ 0 := (volume_pos g).ne'
  have hR : Integrable R μ := (metricScalar_smooth g).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hE : Integrable D₀ μ :=
    (inner0S_contMDiff g (field g) (field g)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Continuous (fun x => (R x - r) ^ 2) :=
    ((metricScalar_smooth g).continuous.sub continuous_const).pow 2
  have hvar : Integrable (fun x => (R x - r) ^ 2) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (x : M) :
      2 * ricciNorm S s x - (S.scalar s x) ^ 2 =
        2 * D₀ x - (R x - r) ^ 2 / 3 - (2 * r / 3) * R x + r ^ 2 / 3 := by
    have he : D₀ x = normSq0S g x 2 (metricRicciAt g x) - (R x) ^ 2 / 3 := by
      change normSq0S g x 2 (field g x) = _
      rw [field_apply, DimensionThree.normSq_traceFreeRicci_eq_in_dimension_three _ _ hdim]
    have hric : S.ricci s x = metricRicciAt g x :=
      SolutionFamily.ricci_apply S.base s x
    change 2 * normSq0S g x 2 (S.ricci s x) - (R x) ^ 2 = _
    rw [he, hric]
    ring
  have havg : (∫ x, R x ∂μ) = r * V := (div_mul_cancel₀ _ hV).symm
  have hconst : μ.real univ = V := rfl
  change (∫ x, 2 * ricciNorm S s x - (S.scalar s x) ^ 2 ∂μ) / V =
    2 * ((∫ x, D₀ x ∂μ) / V) - ((∫ x, (R x - r) ^ 2 ∂μ) / V) / 3 - r ^ 2 / 3
  simp_rw [hpoint]
  have h₁ : Integrable (fun x => 2 * D₀ x - (R x - r) ^ 2 / 3) μ :=
    (hE.const_mul 2).sub (hvar.div_const 3)
  have h₂ : Integrable (fun x => 2 * D₀ x - (R x - r) ^ 2 / 3 - (2 * r / 3) * R x) μ :=
    h₁.sub (hR.const_mul _)
  rw [integral_add h₂ (integrable_const (r ^ 2 / 3)), integral_sub h₁ (hR.const_mul (2*r/3)),
    integral_sub (hE.const_mul 2) (hvar.div_const 3), integral_const_mul, integral_div,
    integral_const_mul, integral_const, smul_eq_mul, hconst, havg]
  field_simp
  ring

/-- Along the normalized inverse clock, the derivative of the actual scalar
average is twice the mean squared trace-free Ricci minus one third of the scalar
variance. The two quantities on the right are measured on the ordinary slice
and the inverse squared metric scale converts them to normalized units. -/
private theorem normalized_averageScalar_hasDerivAt_ordinary (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3) {V₀ s τ : ℝ} (hV : 0 < V₀)
    (hs : s ∈ D.regular) {θ : ℝ → ℝ} (hθs : θ τ = s)
    (hθ : HasDerivAt θ (factor V₀ (S.base.metric s))⁻¹ τ) :
    let g := S.base.metric s
    HasDerivAt (fun u => averageScalar (metric V₀ hV (S.base.metric (θ u))))
      ((2 * meanTraceFreeSq g - scalarVariance g / 3) / (factor V₀ g) ^ 2) τ := by
  let g := S.base.metric s
  let μ := riemannianVolumeMeasure I M g
  let V := volume g
  let a := factor V₀ g
  let r := averageScalar g
  let U := ∫ x, S.scalar s x ∂μ
  let J := ∫ x, 2 * ricciNorm S s x - (S.scalar s x) ^ 2 ∂μ
  have hv : V ≠ 0 := (volume_pos g).ne'
  have ha : a ≠ 0 := (factor_pos hV g).ne'
  have hU : U = r * V := (div_mul_cancel₀ _ hv).symm
  have hquot : HasDerivAt (fun t => averageScalar (S.base.metric t))
      (J / V + r ^ 2) s := by
    apply ((integrated_scalar_hasDerivAt S hS hs).div
      (hasDerivAt_real_volume_of_ricci_flow S hS hs) hv).congr_deriv
    change (J * V - U * (-U)) / V ^ 2 = _
    rw [hU]
    field_simp
    ring
  have hfactor := factor_hasDerivAt S hS hV hs
  rw [hdim] at hfactor
  have hratio := hquot.div hfactor ha
  rw [← hθs] at hratio
  have hclock := hratio.comp τ hθ
  rw [hθs] at hclock
  have hj : J / V = 2 * meanTraceFreeSq g - scalarVariance g / 3 - r ^ 2 / 3 :=
    ordinary_reaction_integral S s hdim
  have heq (u : ℝ) : averageScalar (metric V₀ hV (S.base.metric (θ u))) =
      averageScalar (S.base.metric (θ u)) / factor V₀ (S.base.metric (θ u)) := by
    simp only [metric, averageScalar_scale, div_eq_inv_mul]
  simp_rw [heq]
  apply hclock.congr_deriv
  change ((J / V + r ^ 2) * a - r * (2 / (3 : ℝ) * a * r)) / a ^ 2 * a⁻¹ =
    (2 * meanTraceFreeSq g - scalarVariance g / 3) / a ^ 2
  rw [hj]
  field_simp
  ring

omit [I.Boundaryless] [CompleteSpace E] [Nonempty M] in
private theorem average_under_metric_scale {c : ℝ} (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (k : ℝ) :
    (∫ x, k * f x ∂riemannianVolumeMeasure I M (scaleMetric c hc g)) /
      volume (scaleMetric c hc g) =
        k * ((∫ x, f x ∂riemannianVolumeMeasure I M g) / volume g) := by
  have hfactor : (Real.sqrt c) ^ Module.finrank ℝ E ≠ 0 :=
    (pow_pos (Real.sqrt_pos.mpr hc) _).ne'
  simp only [volume_scale, volume_scaleMetric, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, integral_const_mul]
  field_simp

omit [I.Boundaryless] [Nonempty M] in
private theorem meanTraceFreeSq_scale (hdim : Module.finrank ℝ E = 3)
    {c : ℝ} (hc : 0 < c) (g : SmoothRiemannianMetric I M) :
    meanTraceFreeSq (scaleMetric c hc g) = c⁻¹ ^ 2 * meanTraceFreeSq g := by
  let G := scaleMetric c hc g
  have hp (x : M) : normSq0S G x 2 (field G x) = c⁻¹ ^ 2 * normSq0S g x 2 (field g x) := by
    rw [field_apply, DimensionThree.normSq_traceFreeRicci_eq_in_dimension_three _ _ hdim,
      field_apply, DimensionThree.normSq_traceFreeRicci_eq_in_dimension_three _ _ hdim]
    simp only [G, metricRicciAt_scaleMetric, normSq0S_scale, metricScalarAt_scaleMetric]
    ring
  change (∫ x, normSq0S G x 2 (field G x) ∂riemannianVolumeMeasure I M G) / volume G = _
  simp_rw [hp]
  exact average_under_metric_scale hc g _ _

omit [I.Boundaryless] [Nonempty M] in
private theorem scalarVariance_scale {c : ℝ} (hc : 0 < c) (g : SmoothRiemannianMetric I M) :
    scalarVariance (scaleMetric c hc g) = c⁻¹ ^ 2 * scalarVariance g := by
  let G := scaleMetric c hc g
  have hp (x : M) : (metricScalarAt G x - averageScalar G) ^ 2 =
      c⁻¹ ^ 2 * (metricScalarAt g x - averageScalar g) ^ 2 := by
    simp only [G, metricScalarAt_scaleMetric, averageScalar_scale]
    ring
  change (∫ x, (metricScalarAt G x - averageScalar G) ^ 2 ∂riemannianVolumeMeasure I M G) /
    volume G = _
  simp_rw [hp]
  exact average_under_metric_scale hc g _ _

/-- On the actual fixed-volume metric, the time derivative of its own scalar
average is twice the mean squared trace-free Ricci minus one third of its scalar
variance. The inverse clock is evaluated at a regular observation time. -/
theorem normalized_averageScalar_hasDerivAt (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3) {V₀ s τ : ℝ} (hV : 0 < V₀)
    (hs : s ∈ D.regular) {θ : ℝ → ℝ} (hθs : θ τ = s)
    (hθ : HasDerivAt θ (factor V₀ (S.base.metric s))⁻¹ τ) :
    let g := metric V₀ hV (S.base.metric s)
    HasDerivAt (fun u => averageScalar (metric V₀ hV (S.base.metric (θ u))))
      (2 * meanTraceFreeSq g - scalarVariance g / 3) τ := by
  apply (normalized_averageScalar_hasDerivAt_ordinary S hS hdim hV hs hθs hθ).congr_deriv
  dsimp only [metric]
  rw [meanTraceFreeSq_scale hdim, scalarVariance_scale]
  ring

-- End of normalized_averageScalar_hasDerivAt

section NonnegativeRicci

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁]
  [CompleteSpace E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] [T2Space M₁] [CompactSpace M₁] [ConnectedSpace M₁]

/-- Nonnegative Ricci curvature on a connected closed three-dimensional metric
bounds the entire mean-scalar reaction by its directional pinching energy. -/
theorem normalized_mean_reaction_mem_Icc (g : SmoothRiemannianMetric I₁ M₁)
    (hdim : Module.finrank ℝ E₁ = 3)
    (hRic : ∀ (x : M₁) (v : TangentSpace I₁ x), 0 ≤ metricRicciAt g x (vec2 v v)) :
    2 * meanTraceFreeSq g - scalarVariance g / 3 ∈
      Icc (-6 * meanTraceFreeSq g) (2 * meanTraceFreeSq g) := by
  have hv : 0 < volume g := volume_pos g
  have h₀ : 0 ≤ scalarVariance g := div_nonneg (integral_nonneg fun x => sq_nonneg _) hv.le
  have h := AlmostSchur.scalar_variance_le_twenty_four g hdim hRic
  have h₂ : scalarVariance g ≤ 24 * meanTraceFreeSq g := by
    unfold scalarVariance meanTraceFreeSq
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hv.le
  constructor <;> linarith

-- End of normalized_mean_reaction_mem_Icc

end NonnegativeRicci
end RicciFlow.NormalizedMean
