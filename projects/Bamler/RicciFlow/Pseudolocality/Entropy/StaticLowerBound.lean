/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Static.DefectLogSobolev
import RicciFlow.Analysis.Entropy.LocalW

/-! # Exact subprobability local entropy lower bound -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Pseudolocality.Entropy
open RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Entropy
open RicciFlow.Geometry.Comparison.Isoperimetry RicciFlow.Pseudolocality.Static
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Sharp local logarithmic Sobolev gives the exact mass-dependent entropy
bound with the actual scalar-curvature term, without mass normalization. -/
theorem localW_ge_mass_log_defect (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {δ τ : ℝ} (hδ : δ < 1) (hτ : 0 < τ) {U : Set M}
    (hiso : SmoothTestIsoperimetryOn g δ U) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) (hU : IsOpen U) (hs : tsupport f ⊆ U) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let m := ∫ x, f x ^ 2 ∂μ
    m * Real.log (1 - δ) - m * Real.log m +
      τ * (∫ x, metricScalarAt g x * f x ^ 2 ∂μ) ≤ localW g f τ := by
  have h := local_logSobolev_of_smoothTestIsoperimetryOn g hn hδ hτ hiso hf hc hU hs
  have he := (localW_integrable_and_eq g hf hc τ).2
  dsimp only at h he ⊢
  rw [he]
  simp only [finrank_euclideanSpace_fin]
  nlinarith

/-- The exact local entropy lower bound for every compact real test of mass at
most one. The scalar lower bound is imposed only on the original open region;
zero mass is included without division. -/
theorem localW_ge_log_defect_sub_scalar (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {δ κ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    {U : Set M} (hiso : SmoothTestIsoperimetryOn g δ U)
    (hR : ∀ x ∈ U, -κ ≤ metricScalarAt g x) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) (hU : IsOpen U) (hs : tsupport f ⊆ U)
    (hm : (∫ x, f x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤ 1) :
    Real.log (1 - δ) - κ * τ ≤ localW g f τ := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let m := ∫ x, f x ^ 2 ∂μ
  have hm₀ : 0 ≤ m := integral_nonneg (fun x => sq_nonneg (f x))
  have hlogm := Real.mul_log_nonpos hm₀ hm
  have hlogδ : Real.log (1 - δ) ≤ 0 :=
    Real.log_nonpos (sub_nonneg.mpr hδ.le) (sub_le_self _ hδ₀)
  have hbase := localW_ge_mass_log_defect g hn hδ hτ hiso hf hc hU hs
  have hscalar := mul_le_mul_of_nonneg_left
    (integral_scalar_mul_sq_ge g (continuous_of_chart_locallyLipschitz hf) hc hs hR) hτ.le
  have hconstant : Real.log (1 - δ) - κ * τ ≤ m * (Real.log (1 - δ) - κ * τ) := by
    have hneg : Real.log (1 - δ) - κ * τ ≤ 0 := sub_nonpos.mpr
      (hlogδ.trans (mul_nonneg hκ hτ.le))
    simpa only [one_mul] using mul_le_mul_of_nonpos_right hm hneg
  dsimp only at hbase
  change m * Real.log (1 - δ) - m * Real.log m +
    τ * (∫ x, metricScalarAt g x * f x ^ 2 ∂μ) ≤ localW g f τ at hbase
  change τ * (-κ * m) ≤ τ * (∫ x, metricScalarAt g x * f x ^ 2 ∂μ) at hscalar
  nlinarith

/-- The source C1 almost-Euclidean hypothesis supplies the same subprobability
bound by restriction to connected smooth tests. -/
theorem localW_ge_of_almostEuclideanOn (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {δ κ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    {U : Set M} (hiso : AlmostEuclideanOn g δ U)
    (hR : ∀ x ∈ U, -κ ≤ metricScalarAt g x) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) (hU : IsOpen U) (hs : tsupport f ⊆ U)
    (hm : (∫ x, f x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤ 1) :
    Real.log (1 - δ) - κ * τ ≤ localW g f τ :=
  localW_ge_log_defect_sub_scalar g hn hδ₀ hδ hκ hτ hiso.smoothTestIsoperimetryOn
    hR hf hc hU hs hm

end RicciFlow.Pseudolocality.Entropy
