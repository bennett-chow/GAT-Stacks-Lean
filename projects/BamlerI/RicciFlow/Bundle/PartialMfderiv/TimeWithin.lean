/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ParameterDerivativesWithin
import DifferentialGeometry.Bundle.PartialMfderiv.Interior
import DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar

/-! # Commuting spatial and within-time derivatives -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace DifferentialGeometry
open RicciFlow.Analysis
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Commute the actual spatial directional derivative and time derivative within the given set.
No values outside the set are differentiated or extended. -/
theorem hasDerivWithinAt_mvfderiv_time_of_contMDiffOn
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J))
    {t : ℝ} (ht : t ∈ J) {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (J ×ˢ univ))
    (x : M) (v : TangentSpace I x) :
    HasDerivWithinAt (fun r => mvfderiv (I := I) (F r) x v)
      (mvfderiv (I := I) (fun y => derivWithin (fun r => F r y) J t) x v) J t := by
  let Φ : ℝ → E → ℝ := fun r y => F r ((extChartAt I x).symm y)
  let z := extChartAt I x x
  have hz : z ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hV := isOpen_extChartAt_target (I := I) x
  have hΦ : ContDiffOn ℝ ∞ (Function.uncurry Φ) (J ×ˢ (extChartAt I x).target) := by
    exact DifferentialGeometry.Tensor.Coordinates.scalarOnE_contDiffOn_prod x hF
  have hsp := Analysis.spatialFDeriv_contDiffOn hJ hV hΦ
  have htime : ContDiffOn ℝ ∞ (fun r => fderiv ℝ (Φ r) z) J :=
    hsp.comp (contDiffOn_id.prodMk contDiffOn_const) (fun r hr => ⟨hr,hz⟩)
  have hd := (htime.differentiableOn (by simp) t ht).hasDerivWithinAt
  have he := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivWithinAt t hd
  have hcomm := Analysis.fderiv_derivWithin_time_comm hJ hacc hV ht hz hΦ
  rw [← hcomm] at he
  have hFs (r : ℝ) (hr : r ∈ J) : ContMDiff I 𝓘(ℝ) ∞ (F r) := by
    rw [← contMDiffOn_univ]
    exact hF.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun y hy => ⟨hr,hy⟩)
  have hFt : ContMDiff I 𝓘(ℝ) ∞ (fun y => derivWithin (fun r => F r y) J t) := by
    rw [← contMDiffOn_univ]
    exact (contMDiffOn_derivWithin_time hJ hF).comp
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun y hy => ⟨ht,hy⟩)
  have hi := BoundarylessManifold.isInteriorPoint (I := I) (x := x)
  have hright := mvfderiv_eq_fderiv_of_isInteriorPoint hi
    (hFt.mdifferentiable (by simp) x) v
  have hleft (r : ℝ) (hr : r ∈ J) := mvfderiv_eq_fderiv_of_isInteriorPoint hi
    ((hFs r hr).mdifferentiable (by simp) x) v
  rw [hright]
  apply he.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact hleft r hr
  · exact hleft t ht
end DifferentialGeometry
