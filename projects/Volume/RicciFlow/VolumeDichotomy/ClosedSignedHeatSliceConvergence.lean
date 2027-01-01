/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicCore
import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar

/-! # Restricting actual smooth spacetime convergence to a prescribed chart and slice -/

noncomputable section
open Set Filter TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic
open RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- On each physical slice, all spatial jets converge in the same ordinary chart.
The chart coordinates use the tangent model of the open submanifold. -/
theorem closedLine_spatial_chart_of_joint_heat_limit
    (W : Opens M) {J : Set ℝ} (hJ : IsOpen J) (f : ℕ → ℝ × M → ℝ) (u : ℝ × M → ℝ)
    (hf : ∀ n, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n) (J ×ˢ (W : Set M)))
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ u (J ×ˢ (W : Set M)))
    (hj : ∀ c : OpenPartialHomeomorph (ℝ × M) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ).prod 𝓘(ℝ, E))
          ∞ c.symm c.target →
          MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (J ×ˢ (W : Set M)))
            (fun n z => f n (c.symm z)) (fun z => u (c.symm z)))
    {t : ℝ} (ht : t ∈ J) (p : W) :
    MapCInfConvergenceOnCompacts (extChartAt 𝓘(ℝ, E) p).target
      (fun n => scalarOnE (I := 𝓘(ℝ, E)) p (fun x : W => f n (t, x.val)))
      (scalarOnE (I := 𝓘(ℝ, E)) p (fun x : W => u (t, x.val))) := by
  let c := timeSpacetimeChart 𝓘(ℝ, E) (Homeomorph.refl ℝ) W p
  let V := (extChartAt 𝓘(ℝ, E) p).target
  let D := J ×ˢ (W : Set M)
  let S := c.target ∩ c.symm ⁻¹' D
  let φ (y : E) := (t, toEuclidean y)
  have htarget : c.target = univ ×ˢ ((toEuclidean (E := E)).symm ⁻¹' V) := by
    change univ ×ˢ (openDomainEuclideanChart 𝓘(ℝ, E) W p).target = _
    rw [openDomainEuclideanChart_target]
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞ c.symm c.target := by
    rw [htarget]
    exact contMDiffOn_timeSpacetimeChart_symm (θ := Homeomorph.refl ℝ) contDiff_id W p
  have hS : IsOpen S := c.isOpen_inter_preimage_symm (hJ.prod W.isOpen)
  have hV : IsOpen V := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p
  have hφ : ContDiffOn ℝ ∞ φ V :=
    contDiffOn_const.prodMk (toEuclidean (E := E)).contDiff.contDiffOn
  have hval (y : E) : c.symm (φ y) = (t, ((extChartAt 𝓘(ℝ, E) p).symm y).val) := by
    simp only [c, φ, timeSpacetimeChart_symm_apply, Homeomorph.refl_symm,
      Homeomorph.refl_apply, id_eq, ContinuousLinearEquiv.symm_apply_apply]
  have hmap : MapsTo φ V S := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [htarget]
      exact ⟨mem_univ _, by
        simpa only [φ, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hy⟩
    · change c.symm (φ y) ∈ D
      rw [hval]
      exact ⟨ht, Subtype.property _⟩
  have hs (F : ℝ × M → ℝ) (hF : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ F D) :
      ContDiffOn ℝ ∞ (fun z => F (c.symm z)) S :=
    (hF.comp (hcs.mono inter_subset_left) (fun _ h => h.2)).contDiffOn
  have hc := (hj c hcs).precomp hV hS hφ hmap (fun n => hs _ (hf n)) (hs _ hu)
  apply hc.congr hV
  · intro n y _
    simp only [hval, scalarOnE]
  · intro y _
    simp only [hval, scalarOnE]

end RicciFlow.VolumeDichotomy
