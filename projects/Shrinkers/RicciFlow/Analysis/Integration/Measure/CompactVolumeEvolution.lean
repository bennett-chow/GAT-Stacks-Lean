/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity

/-! # Volume evolution for compact flows with constant scalar curvature -/

set_option autoImplicit false
noncomputable section
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem hasDerivAt_volume_of_ricciFlow_constant_scalar
    (g : ℝ → SmoothRiemannianMetric I M) {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    {t R : ℝ} (ht : t ∈ U)
    (hpde : ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x X Y) (-2 * ricciTensor (g t) x X Y) t)
    (hR : ∀ x : M, metricScalarAt (g t) x = R) :
    HasDerivAt (fun s => ((riemannianMeasureFamily g s) univ).toReal)
      (-R * ((riemannianMeasureFamily g t) univ).toReal) t := by
  let (s : ℝ) : IsFiniteMeasure (riemannianMeasureFamily g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support g hU
    (chartGramMatrix_joint_contMDiffOn g U hg) (fun _ _ => (1 : ℝ))
    contMDiffOn_const isCompact_univ (fun _ _ x hx => (hx (mem_univ x)).elim) ht
  have htrace (x : M) : (1 / 2 : ℝ) * traceTimeDerivMetric I g t x = -R := by
    rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde x, hR]
    ring
  simpa only [deriv_const, zero_add, mul_one, htrace, integral_const, smul_eq_mul,
    Measure.real, mul_comm, one_mul] using hd

theorem hasDerivAt_inverse_volume_of_ricciFlow_constant_scalar [Nonempty M]
    (g : ℝ → SmoothRiemannianMetric I M) {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    {t R : ℝ} (ht : t ∈ U)
    (hpde : ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x X Y) (-2 * ricciTensor (g t) x X Y) t)
    (hR : ∀ x : M, metricScalarAt (g t) x = R) :
    HasDerivAt (fun s => (((riemannianMeasureFamily g s) univ).toReal)⁻¹)
      (R / ((riemannianMeasureFamily g t) univ).toReal) t := by
  let μ := riemannianMeasureFamily g t
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g t)
  have hvol : (μ univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos (NeZero.ne (μ univ)) (measure_ne_top _ _)).ne'
  have hd := (hasDerivAt_volume_of_ricciFlow_constant_scalar g hU hg ht hpde hR).inv hvol
  convert hd using 1
  change R / (μ univ).toReal = -(-R * (μ univ).toReal) / (μ univ).toReal ^ 2
  field_simp

end DifferentialGeometry.Integral.Measure
