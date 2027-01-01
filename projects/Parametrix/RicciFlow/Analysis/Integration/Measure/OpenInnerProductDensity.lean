/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.EuclideanParamDensity
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-! # Actual volume ratio on an open inner product space -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal InnerProductSpace
namespace RicciFlow.Analysis.Integration.Measure
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] (U : TopologicalSpace.Opens F)
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : LocallyCompactSpace U := U.isOpen.locallyCompactSpace

omit [FiniteDimensional ℝ F] in
/-- The preferred extended chart of an open Euclidean domain is its actual inclusion. -/
theorem extChartAt_openInnerProduct (p : U) :
    (extChartAt 𝓘(ℝ, F) p : U → F) =
      Subtype.val := rfl

omit [FiniteDimensional ℝ F] in
/-- Every preferred chart of the open Euclidean parameter domain covers it. -/
theorem extChartAt_openInnerProduct_source (p : U) :
    (extChartAt 𝓘(ℝ, F) p).source = univ := by
  simp only [extChartAt_source, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq,
    OpenPartialHomeomorph.subtypeRestr_source, OpenPartialHomeomorph.refl_source, preimage_univ]

omit [FiniteDimensional ℝ F] in
/-- Its actual inverse tangent frame is the coordinate identity at every point. -/
theorem inverse_chart_frame_openInnerProduct (p x : U) (v : F) :
    (trivializationAt (F)
      (TangentSpace 𝓘(ℝ, F)) p).symmL ℝ x v = v := by
  let T := trivializationAt (F)
    (TangentSpace 𝓘(ℝ, F)) p
  have hx : x ∈ (chartAt (F) p).source := by
    have hh : x ∈ (extChartAt 𝓘(ℝ, F) p).source := by
      rw [extChartAt_openInnerProduct_source]; trivial
    simpa only [extChartAt_source] using hh
  have hbase : x ∈ T.baseSet := by
    simpa only [T, trivializationAt_baseSet_eq_chartAt_source] using hx
  have hd : T.continuousLinearMapAt ℝ x =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F)
        (Subtype.val : U → F) x := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hx]
    rw [extChartAt_openInnerProduct]
  have hi := T.continuousLinearMapAt_symmL (R := ℝ) hbase v
  rw [hd] at hi
  exact (mfderiv_subtype_val_apply (I := 𝓘(ℝ, F))
    U x (T.symmL ℝ x v)).symm.trans hi

/-- Canonical Riemannian volume relative to the actual Euclidean metric
is exactly the Gram determinant in any orthonormal basis. -/
theorem riemannianVolumeDensity_openInnerProduct
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F) (x : U) :
    riemannianVolumeDensity ((euclideanMetric (E := F)).restrictOpen U) h x =
      Real.sqrt (Matrix.of fun i j => h.inner x (b i) (b j)).det := by
  let q := (euclideanMetric (E := F)).restrictOpen U
  have hh := modelHaarScalarFactor_mul_chartDensity h x x b
  have hq := modelHaarScalarFactor_mul_chartDensity q x x b
  simp only [inverse_chart_frame_openInnerProduct] at hh hq
  have hqgram : (Matrix.of fun i j => q.inner x (b i) (b j)) =
      (1 : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ) := by
    ext i j
    change ⟪b i, b j⟫_ℝ = _
    exact b.inner_eq_ite i j
  rw [hqgram, Matrix.det_one, Real.sqrt_one] at hq
  rw [riemannianVolumeDensity_apply_of_mem_chart_source q h x (mem_chart_source F x)]
  change chartDensity h x x / chartDensity q x x = _
  rw [← hh]
  have hpos := chartDensity_pos q x (mem_baseSet_trivializationAt F (TangentSpace 𝓘(ℝ, F)) x)
  apply (div_eq_iff hpos.ne').mpr
  rw [mul_right_comm, hq, one_mul]

end RicciFlow.Analysis.Integration.Measure
