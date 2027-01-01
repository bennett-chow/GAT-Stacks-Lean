/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Curvature.Metric.Defs

/-! # Canonical Hessian continuity on physical time sets

Spatial chart differentiation on open chart domains preserves joint regularity
relative to a closed time interval. No extension of an evolution equation is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.DivergenceTheorem
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
/-- Actual canonical Hessians are continuous as tensor families on a physical time
set, including endpoints. The scalar slices are bundled smooth functions. -/
theorem hessianSec_family_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (J ×ˢ univ)) :
    tensor0SFamilyContinuousOnSet 2 J (fun r x =>
      hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (f r) (f r).contMDiff x) := by
  have hchart (α : M) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => scalarOnE (I := I) α (f p.1) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
    have harg : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod I) ∞
        (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
        (J ×ˢ interior (extChartAt I α).target) :=
      contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm α).comp
        (f := fun p : ℝ × E => p.2) contMDiffOn_snd
        (fun _ hp => (interior_subset hp.2 : _ ∈ (extChartAt I α).target)))
    have hh := hf.comp harg (fun _ hp => ⟨hp.1, mem_univ _⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffOn
  have hfirst (α : M) (i : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => partialDeriv i (scalarOnE (I := I) α (f p.1)) p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
    (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
      (G := fun r z => scalarOnE (I := I) α (f r) z) hJ isOpen_interior
      (hchart α)).clm_apply (contDiffOn_const (c := chartModelBasis E i))
  have hsecond (α : M) (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartIteratedPartialDeriv (I := I) α (f p.1) i j p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
    (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
      (G := fun r z => partialDeriv j (scalarOnE (I := I) α (f r)) z)
      hJ isOpen_interior (hfirst α j)).clm_apply
        (contDiffOn_const (c := chartModelBasis E i))
  have hH (α : M) (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartHessianTensor (g p.1) α (f p.1) i j
        ((extChartAt I α).symm p.2))
      (J ×ˢ interior (extChartAt I α).target) := by
    have hh := (hsecond α i j).sub (ContDiffOn.sum (s := Finset.univ) fun k _ =>
      (chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg hJ α i j k).mul (hfirst α k))
    apply hh.congr
    intro p hp
    simp only [chartHessianTensor_def,
      (extChartAt I α).right_inv (interior_subset hp.2)]
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun α => chartLeviCivitaGoodSet (I := I) α)
    (hN := fun α => (chartLeviCivitaGoodSet_isOpen (I := I) α).mem_nhds
      (self_mem_chartLeviCivitaGoodSet (I := I) (α := α)))
  intro α idx
  have hincl : ContinuousOn
      (fun q : {t : ℝ // t ∈ J} × M => ((q.1 : ℝ), extChartAt I α q.2))
      {q : {t : ℝ // t ∈ J} × M | q.2 ∈ chartLeviCivitaGoodSet (I := I) α} :=
    (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        (fun _ hq => chartLeviCivitaGoodSet_mem_extChartAt_source hq))
  refine ((hH α (idx 0) (idx 1)).continuousOn.comp hincl
    (fun q hq => ⟨q.1.2, chartLeviCivitaGoodSet_extChartAt_mem_interior hq⟩)).congr ?_
  intro q hq
  have hleft : (extChartAt I α).symm (extChartAt I α q.2) = q.2 :=
    (extChartAt I α).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source hq)
  have hslots : (fun k => chartBasisVecFiber (I := I) α (idx k) q.2) =
      vec2 (chartBasisVecFiber (I := I) α (idx 0) q.2)
        (chartBasisVecFiber (I := I) α (idx 1) q.2) := by
    funext k
    fin_cases k <;> rfl
  simp only [Function.comp_apply]
  rw [hslots]
  rw [hessSec_inner_cov (metricCov (g q.1.1)) (metricCov_smooth (g q.1.1))
    (g q.1.1) (leviCivitaConnectionOfMetric_isMetricCompatible (g q.1.1))
    (f q.1.1) (f q.1.1).contMDiff]
  rw [show gradientFun (g q.1.1) (f q.1.1) = gradFun (g q.1.1) (f q.1.1) from rfl]
  rw [show metricCov (g q.1.1) = LeviCivita (g q.1.1) from rfl]
  rw [abstractHessian_eq_inner_cov_gradFun_extend (g q.1.1) (f q.1.1).contMDiff]
  rw [chartAlphaMatrixIdentity_holds (g q.1.1) α (f q.1.1).contMDiff
    (chartLeviCivitaGoodSet_mem_chartAt_source hq) (idx 0) (idx 1)]
  rw [hleft]
end DifferentialGeometry.Geometry.Operator
