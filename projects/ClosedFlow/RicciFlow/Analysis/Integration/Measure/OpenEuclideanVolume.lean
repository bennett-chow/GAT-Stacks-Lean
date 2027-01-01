/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianChartVolume
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! # Actual volume density on an open Euclidean parameter domain -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Manifold.Coarea
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : LocallyCompactSpace U := U.isOpen.locallyCompactSpace

/-- The preferred extended chart of an open Euclidean domain is its actual inclusion. -/
theorem extChartAt_openEuclidean (p : U) :
    (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p : U → EuclideanSpace ℝ (Fin n)) =
      Subtype.val := rfl

/-- Every preferred chart of the open Euclidean parameter domain covers it. -/
theorem extChartAt_openEuclidean_source (p : U) :
    (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).source = univ := by
  simp only [extChartAt_source, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq,
    OpenPartialHomeomorph.subtypeRestr_source, OpenPartialHomeomorph.refl_source, preimage_univ]

/-- Its actual inverse tangent frame is the coordinate identity at every point. -/
theorem inverse_chart_frame_openEuclidean (p x : U) (v : EuclideanSpace ℝ (Fin n)) :
    (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p).symmL ℝ x v = v := by
  let T := trivializationAt (EuclideanSpace ℝ (Fin n))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p
  have hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source := by
    have hh : x ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).source := by
      rw [extChartAt_openEuclidean_source]; trivial
    simpa only [extChartAt_source] using hh
  have hbase : x ∈ T.baseSet := by
    simpa only [T, trivializationAt_baseSet_eq_chartAt_source] using hx
  have hd : T.continuousLinearMapAt ℝ x =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (Subtype.val : U → EuclideanSpace ℝ (Fin n)) x := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hx]
    rw [extChartAt_openEuclidean]
  have hi := T.continuousLinearMapAt_symmL (R := ℝ) hbase v
  rw [hd] at hi
  exact (mfderiv_subtype_val_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    U x (T.symmL ℝ x v)).symm.trans hi

/-- The normalized chart density is precisely the Gram determinant of the
actual metric on the standard Euclidean parameter vectors. -/
theorem euclideanChartDensity_openEuclidean
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) U) (p x : U) :
    euclideanChartDensity g p x = Real.sqrt (Matrix.of fun i j : Fin n =>
      g.inner x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det := by
  unfold euclideanChartDensity
  simp only [inverse_chart_frame_openEuclidean]

/-- Actual Riemannian volume on an open Euclidean parameter domain has its
standard-coordinate Gram density, including arbitrary measurable pieces. -/
theorem riemannianVolumeMeasure_openEuclidean
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) U) (p : U)
    {S : Set U} (hS : MeasurableSet S) :
    riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := U) g S =
      ∫⁻ y in (Subtype.val : U → EuclideanSpace ℝ (Fin n)) '' S,
        ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin n =>
          g.inner ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).symm y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det) := by
  rw [riemannianVolumeMeasure_chart_set_euclidean g p hS (by
    rw [extChartAt_openEuclidean_source]; exact subset_univ S), extChartAt_openEuclidean]
  apply lintegral_congr
  intro y
  rw [euclideanChartDensity_openEuclidean]

end RicciFlow.Analysis.Integration.Measure
