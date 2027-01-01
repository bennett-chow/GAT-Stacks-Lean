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
