/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.WholeGeometric
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! Physical density and mass-coefficient scaling on the original manifold. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.TensorMetric
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Constant metric scaling has its actual native volume density. -/
theorem density_scale (h : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (x : M) :
    density h (scaleMetric c hc h) x = Real.sqrt (c ^ Module.finrank ℝ E) := by
  rw [density, riemannianVolumeDensity_apply_of_mem_chart_source h _ x (mem_chart_source H x),
    chartDensity_scale]
  have hp := chartDensity_pos h x (mem_chart_source H x)
  exact mul_div_cancel_right₀ _ (ne_of_gt hp)

/-- Physical cotangent mass scales by volume density divided by the metric scale. -/
theorem covCoefficient_scale (h : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    covCoefficient h (scaleMetric c hc h) x α =
      (Real.sqrt (c ^ Module.finrank ℝ E) / c) • α := by
  ext v
  have he := inner_metricSharp (scaleMetric c hc h) x α.toLinearMap v
  rw [scaleMetric_inner] at he
  change c * h.inner x (metricSharp (scaleMetric c hc h) x α.toLinearMap) v = α v at he
  simp only [covCoefficient, density_scale, _root_.smul_apply, smul_eq_mul]
  rw [← he]
  field_simp

/-- Physical tangent mass scales by volume density times the metric scale. -/
theorem vecCoefficient_scale (h : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (x : M) (v : TangentSpace I x) :
    vecCoefficient h (scaleMetric c hc h) x v =
      (Real.sqrt (c ^ Module.finrank ℝ E) * c) • v := by
  have hs : metricSharp h x ((scaleMetric c hc h).inner x v).toLinearMap = c • v := by
    apply (metricFlatMap h x).injective
    ext w
    rw [metricFlatMap_apply, metricFlatMap_apply, inner_metricSharp]
    change (scaleMetric c hc h).inner x v w = h.inner x (c • v) w
    simp only [scaleMetric_inner, map_smul, _root_.smul_apply, smul_eq_mul]
  simp only [vecCoefficient, density_scale, hs, smul_smul]

/-- A scalar coefficient on the actual core forces the same scalar action on the completion. -/
theorem l2Action_eq_smul (h g : SmoothRiemannianMetric I M) (Ω : Set M) (a : ℝ)
    (ha : ∀ x α, covCoefficient h g x α = a • α)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : L2Action h g Ω A) (f : nativeDomainL2 h Ω 0 1) : A f = a • f := by
  refine (nativeInteriorL2Map_dense h Ω).induction_on f
    (isClosed_eq A.continuous (continuous_id.const_smul a)) ?_
  intro u
  rw [l2Action_core h g Ω A hA]
  have hu : interiorMultiplier h h g Ω u = a • u := by
    apply Subtype.ext
    apply nativeCoreCovector_injective h
    funext x
    change nativeCoreCovector h (coreMultiply h h g u.val) x =
      nativeCoreCovector h (a • u.val) x
    rw [coreMultiply_apply, ha]
    rfl
  rw [hu, map_smul]

end Pro.MovingMass
