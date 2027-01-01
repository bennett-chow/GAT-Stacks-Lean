/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionSmooth
import RicciFlow.Geometry.RicciFlowSolution
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric

/-! # Joint continuity of the chart metric coefficients, and the smoothness child

`regularChartMetricCoordContinuous` proves `RegularChartMetricCoordContinuousStatement`: near a
point `((σ₀, z₀), v₀)` with `σ₀` interior to the chart times, the chart metrics form a solution
on a closed slab `[a, b] ∋ σ₀` (`IsRicciFlowOn.isSolutionOn_closed`), whose metric tensor family
is jointly continuous (`metricTensor_cont`); evaluating it along the continuous base point
`c'⁻¹ z` and the continuous bundled derivative `(z, v) ↦ (c'⁻¹ z, dc'⁻¹ v)`
(`ContMDiffOn.continuousOn_tangentMapWithin`) gives a continuous function
(`tensor0SFamilyContinuousOnSet.eval_continuous`).

`limitRowGlueTransitionSmooth` then proves `LimitRowGlueTransitionSmoothStatement E` with no
remaining child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Function Bundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Joint continuity of the chart metric coefficients** (the child
`RegularChartMetricCoordContinuousStatement`, proved). See the module docstring. -/
theorem regularChartMetricCoordContinuous : RegularChartMetricCoordContinuousStatement.{u} := by
  intro I F c c' hc'
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hT : ContinuousOn (tangentMapWithin (𝓡 c.dim) (𝓡 c.dim) c'.symm c'.target)
      (TotalSpace.proj ⁻¹' c'.target) :=
    hcs.continuousOn_tangentMapWithin (by simp) c'.open_target.uniqueMDiffOn
  intro q hq
  obtain ⟨⟨hσ, hz⟩, -⟩ := hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q.1.1 hσ
  have hab : q.1.1 - ε / 2 < q.1.1 + ε / 2 := by linarith
  have hsub : Icc (q.1.1 - ε / 2) (q.1.1 + ε / 2) ⊆ c.times := fun t ht => by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hS := c.isRicciFlowOn.isSolutionOn_closed hab hsub
  have hA := hS.smoothMetric.metricTensor_cont
  set W : Set ((ℝ × EuclideanSpace ℝ (Fin c.dim)) × EuclideanSpace ℝ (Fin c.dim)) :=
    (Ioo (q.1.1 - ε / 2) (q.1.1 + ε / 2) ×ˢ c'.target) ×ˢ univ with hW
  have hWo : IsOpen W := (isOpen_Ioo.prod c'.open_target).prod isOpen_univ
  have hqW : q ∈ W := ⟨⟨⟨by linarith, by linarith⟩, hz⟩, mem_univ _⟩
  refine ContinuousAt.continuousWithinAt (ContinuousOn.continuousAt ?_ (hWo.mem_nhds hqW))
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun p : W =>
      (⟨p.1.1.2, p.1.2⟩ : TangentBundle (𝓡 c.dim) (EuclideanSpace ℝ (Fin c.dim)))) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 c.dim)).symm.continuous.comp
      ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  have hv : Continuous (fun p : W => TotalSpace.mk' (EuclideanSpace ℝ (Fin c.dim))
      (E := fun x : c.Carrier => TangentSpace (𝓡 c.dim) x) (c'.symm p.1.1.2)
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm p.1.1.2 p.1.2)) := by
    refine (hT.comp_continuous h1 fun p => p.2.1.2).congr fun p => ?_
    change (⟨c'.symm p.1.1.2, mfderivWithin (𝓡 c.dim) (𝓡 c.dim) c'.symm c'.target p.1.1.2
      p.1.2⟩ : TangentBundle (𝓡 c.dim) c.Carrier) = _
    rw [mfderivWithin_of_isOpen c'.open_target p.2.1.2]
  have hmain := hA.eval_continuous (P := W) (τ := fun p => p.1.1.1)
    (b := fun p => c'.symm p.1.1.2)
    (v := fun _ p => mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm p.1.1.2 p.1.2)
    (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
    (fun p => Ioo_subset_Icc_self p.2.1.1)
    (c'.continuousOn_symm.comp_continuous
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)) fun p => p.2.1.2)
    (fun _ => hv)
  refine hmain.congr fun p => ?_
  rw [metricTensorField_apply]
  rfl

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smoothness of the transitions, proved** (`LimitRowGlueTransitionSmoothStatement E`):
`limitRowGlueTransitionSmooth_of_child` with its child `regularChartMetricCoordContinuous`. -/
theorem limitRowGlueTransitionSmooth : LimitRowGlueTransitionSmoothStatement.{u} E :=
  limitRowGlueTransitionSmooth_of_child regularChartMetricCoordContinuous

end RicciFlow.Bamler.Structure
