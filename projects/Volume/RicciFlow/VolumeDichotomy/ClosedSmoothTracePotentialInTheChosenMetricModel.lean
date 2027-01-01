/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCubicDefectInPrescribedMetricCoordinates
import RicciFlow.VolumeDichotomy.ClosedCanonicalPotentialAcrossTheMetricChart

/-! # Smoothness at the chosen metric point of a continuous soliton trace potential -/
noncomputable section
open Set Filter Function Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold Topology ContDiff NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2

/-- On the chosen Riemannian model, the continuous potential is smooth at the
base point even if the base point belongs to the closed exceptional set. -/
theorem metric_model_smooth_potential_of_trace_on_regular_locus
    {X : Type*} [MetricSpace X] (o : X) (bad : Set X) (closed : IsClosed bad)
    (tubes : ∀ (k : ℕ) (U : Set X) (f : X → EuclideanSpace ℝ (Fin 4)) (L : ℝ≥0),
      LipschitzOnWith L f U → ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ →
        volume (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) < ⊤ ∧
        volume.real (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) ≤ C * r ^ 3)
    (M : PointedRiemannianManifold (𝓡 4)) (j : M.M → X) (hj : Topology.IsOpenEmbedding j)
    (p : M.M) (metric : ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    (H : M.M → ℝ) (cont : Continuous H) (τ : ℝ)
    (off : ∀ y, j y ∉ bad → ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ H y ∧
      laplacian (LeviCivita M.metric) M.metric H y = 4 / (2 * τ) - metricScalarAt M.metric y) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ H p := by
  let c := chartAt (EuclideanSpace ℝ (Fin 4)) p
  let e := extChartAt (𝓡 4) p
  obtain ⟨K,_,atK,domain,S,cpS,which,C,_,δ,small,vol⟩ :=
    cubic_defect_in_prescribed_metric_coordinates o bad closed tubes M j hj p metric
  let O := c '' interior K
  have op : IsOpen O :=
    c.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans domain)
  have src : K ⊆ e.source := by simpa only [e, extChartAt_source] using domain
  have inside : O ⊆ e.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_source (src (interior_subset hz))
  have base : e p ∈ O := mem_image_of_mem c atK
  have point (y) (hy : y ∈ O \ S) : j (e.symm y) ∉ bad := by
    rcases hy with ⟨⟨z,hz,rfl⟩,good⟩
    have inK := interior_subset hz
    change j (e.symm (e z)) ∉ bad
    rw [e.left_inv (src inK)]
    exact fun h => good ((which z inK).mpr h)
  let f := H ∘ e.symm
  have continuousF : ContinuousOn f O :=
    cont.continuousOn.comp (continuousOn_extChartAt_symm p |>.mono inside) (mapsTo_univ _ _)
  have back (y : EuclideanSpace ℝ (Fin 4)) (hy : y ∈ O) :
      f ∘ e =ᶠ[𝓝 (e.symm y)] H := by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds (e.map_target (inside hy))] with z hz
    exact congrArg H (e.left_inv hz)
  obtain ⟨smooth,_,unique⟩ := canonical_smooth_potential_of_soliton_trace_and_cubic_tubes
    M.metric p τ op cpS.isClosed inside small vol f (by
      apply contMDiffOn_iff_contDiffOn.mp
      intro y hy
      have inv := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (inside hy.1))
      exact (((off _ (point _ hy)).1).comp y inv).contMDiffWithinAt) (by
      intro A cp sub
      obtain ⟨B,bd⟩ := cp.exists_bound_of_continuousOn (continuousF.mono sub)
      exact ⟨B,fun y hy => bd y hy.1⟩) (by
      intro y hy
      obtain ⟨sm,eqn⟩ := off _ (point _ hy)
      exact (laplacian_congr_of_eventuallyEq (LeviCivita M.metric) M.metric
        (sm.congr_of_eventuallyEq (back y hy.1)) sm (back y hy.1)).trans eqn)
  have smoothF := smooth.congr (unique f continuousF (fun _ _ => rfl))
  have atBase := contMDiffAt_iff_contDiffAt.mpr (smoothF.contDiffAt (op.mem_nhds base))
  have psource := mem_extChartAt_source (I := 𝓡 4) p
  have germ : H =ᶠ[𝓝 p] f ∘ e := by
    simpa only [e.left_inv psource] using (back (e p) base).symm
  exact (atBase.comp p (contMDiffAt_extChartAt (I := 𝓡 4))).congr_of_eventuallyEq germ

end RicciFlow.VolumeDichotomy
