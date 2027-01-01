/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Operator.Hessian.NormContinuity
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSignedDefectLimit
import RicciFlow.VolumeDichotomy.ClosedStrongLineStageCoordinate

/-! # Spatial defects and the time derivative of a chart heat coordinate -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator Function
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Continuity of the two intrinsic spatial defects of a smooth signed field
on an interior time band of the chosen regular chart. -/
theorem closedChart_signed_spatial_defects_continuous {I : Set ℝ} {F : MetricFlow.{u} I}
    (φ : F.RegularChart) (W : Opens φ.Carrier) {l r : ℝ} (hlr : l < r)
    (hin : Icc l r ⊆ φ.times) (u : ℝ × φ.Carrier → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ u (Ioo l r ×ˢ (W : Set φ.Carrier))) :
    let m (t : ℝ) := (φ.metric t).restrictOpen W
    let us (t : ℝ) (x : W) := u (t,x.val)
    let G (t : ℝ) (x : W) := |normGradSqFun (m t) (us t) x - 1|
    let B (t : ℝ) (x : W) := normSq0S (m t) x 2 (hessTensorAt (m t) (us t) x)
    ContinuousOn (uncurry G) (Ioo l r ×ˢ univ) ∧ ContinuousOn (uncurry B) (Ioo l r ×ˢ univ) := by
  intro m us G B
  have hu : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ (uncurry us) (Ioo l r ×ˢ univ) :=
    hv.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn
      (fun z hz => ⟨hz.1, z.2.property⟩)
  have hflow := (φ.isRicciFlowOn.mono hin).restrictOpen W
  let S : SolutionOn (RealTimeInterval.closed l r hlr.le) := { base.metric := m }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hlr hflow
  have hm := ((hflow.locallySmooth l (left_mem_Icc.mpr hlr.le) r (right_mem_Icc.mpr hlr.le)
    hlr.le).contMDiffOn).mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hG : ContinuousOn (uncurry G) (Ioo l r ×ˢ univ) :=
    ((contMDiffOn_gradient_energy_of_joint_metric_within_normed m hm hu).continuousOn.sub
      continuousOn_const).abs
  have hB : ContinuousOn (uncurry B) (Ioo l r ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn m (uniqueDiffOn_Ioo l r) hm
      (hS.smoothMetric.metricTensor_cont.mono Ioo_subset_Icc_self) us hu
  exact ⟨hG,hB⟩

/-- The heat equation gives zero time derivative wherever the covariant Hessian vanishes. -/
theorem closedChart_caloric_deriv_eq_zero_of_hess {I : Set ℝ} {F : MetricFlow.{u} I}
    (φ : F.RegularChart) (W : Opens φ.Carrier) {l r t : ℝ} (ht : t ∈ Ioo l r)
    (u : ℝ × φ.Carrier → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ u (Ioo l r ×ˢ (W : Set φ.Carrier)))
    (x : W) :
    let m := (φ.metric t).restrictOpen W
    let v (y : W) := u (t,y.val)
    hessTensorAt m v x = 0 →
    HasDerivAt (fun s => u (s,x.val)) (laplacian (LeviCivita m) m v x) t →
    HasDerivAt (fun s => u (s,x.val)) 0 t := by
  intro m v hh heat
  have hs : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ v := contMDiffOn_univ.mp
    (hu.comp (contMDiff_const.prodMk contMDiff_subtype_val).contMDiffOn
      fun y _ => ⟨ht,y.property⟩)
  have htrace := lap_eq_hess_on m isOpen_univ hs.contMDiffOn (mem_univ x)
  rw [hh] at htrace
  have htzero := metricTracePair0SAt_smul m (x := x) 0 (hessTensorAt m v x)
  simp only [zero_smul, zero_mul] at htzero
  exact heat.congr_deriv (htrace.trans htzero)

end RicciFlow.VolumeDichotomy
