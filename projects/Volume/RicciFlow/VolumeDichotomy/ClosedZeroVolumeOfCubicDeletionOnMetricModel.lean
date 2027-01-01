/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCubicDefectInPrescribedMetricCoordinates
import RicciFlow.VolumeDichotomy.ClosedPersistentConjugateSliceDensities
import DifferentialGeometry.Analysis.Integration.Measure.NullImage

/-! # Riemannian volume of the deleted set on the prescribed metric model -/
noncomputable section
open Set Filter Function Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private theorem modelHaar_null_of_haar_null {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [m : MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] {S : Set E} (null : ν S = 0) :
    modelHaar (E := E) S = 0 := by
  have hm : m = borel E := BorelSpace.measurable_eq
  subst m
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  exact (Measure.absolutelyContinuous_isAddHaarMeasure (modelHaar (E := E)) ν) null

/-- The deleted positions have zero Riemannian volume in the actual metric witness.
The proof transfers the Euclidean tube bound through each prescribed coordinate chart
and uses a countable cover of that same manifold. -/
theorem metric_model_volume_zero_of_cubic_spatial_deletion {X : Type*} [MetricSpace X] (o : X)
    (bad : Set X) (closed : IsClosed bad)
    (tubes : ∀ (k : ℕ) (U : Set X) (f : X → EuclideanSpace ℝ (Fin 4)) (L : ℝ≥0),
      LipschitzOnWith L f U → ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ →
        volume (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) < ⊤ ∧
        volume.real (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) ≤ C * r ^ 3)
    (M : PointedRiemannianManifold (𝓡 4)) (j : M.M → X) (hj : Topology.IsOpenEmbedding j)
    (distance : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y) :
    riemannianVolumeMeasure (𝓡 4) M.M M.metric (j ⁻¹' bad) = 0 := by
  let μ := riemannianVolumeMeasure (𝓡 4) M.M M.metric
  have localNull (p : M.M) : ∃ K ∈ 𝓝 p, μ (K ∩ j ⁻¹' bad) = 0 := by
    let e := extChartAt (𝓡 4) p
    obtain ⟨K,_,hk,domain,S,_,which,_,_,_,small,vol⟩ :=
      cubic_defect_in_prescribed_metric_coordinates o bad closed tubes M j hj p (distance p)
    have haar : modelHaar (E := EuclideanSpace ℝ (Fin 4)) S = 0 :=
      modelHaar_null_of_haar_null volume
        (measure_mono_null subset_closure (closure_null_of_cubic_spatial_tubes small vol))
    have der := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p).mdifferentiableOn
      (by simp)
    have null := riemannianVolumeMeasure_image_eq_zero_of_mdifferentiableOn M.metric
      (der.mono (show S ∩ e.target ⊆ e.target from inter_subset_right))
      (measure_mono_null inter_subset_left haar)
    refine ⟨K,mem_interior_iff_mem_nhds.mp hk,measure_mono_null ?_ null⟩
    intro y hy
    have source : y ∈ e.source := by
      simpa only [e,extChartAt_source] using domain hy.1
    exact ⟨e y,⟨(which y hy.1).mpr hy.2,e.map_source source⟩,e.left_inv source⟩
  choose K near null using localNull
  obtain ⟨Z,count,cover⟩ := countable_cover_nhds_of_sigmaCompact near
  apply measure_mono_null _ ((measure_biUnion_null_iff count).mpr (fun z _ => null z))
  intro x hx
  obtain ⟨z,hz,inside⟩ := mem_iUnion₂.mp (cover.ge (mem_univ x))
  exact mem_iUnion₂.mpr ⟨z,hz,inside,hx⟩

end RicciFlow.VolumeDichotomy
