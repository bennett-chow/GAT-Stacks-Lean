/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalPhysicalKernelDilation
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNativeSmoothCurves
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNativeChartGerms
import DifferentialGeometry.Geometry.Operator.Pullback

/-! # The velocity of an original trajectory in a prescribed regular chart -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Reexpress an actual calibrated trajectory in any native chart through its
point. Both the velocity and the spacetime representative refer to the entire
prescribed chart, allowing its existing heat equation to be used directly. -/
theorem HasOriginalNativeCharacteristicAt.in_prescribed_chart {I : Set ℝ}
    {S : MetricFlowPair.{u} I} {ord : S.times.OrdConnected} {n : ℕ} {W : ℝ}
    {z : ℝ → S.flow.SpaceTime} {t : ℝ} (native : HasOriginalNativeCharacteristicAt S ord n W z t)
    {H : ℝ≥0} (conc : S.flow.IsHConcentrated H) (past : S.times ⊆ Iio (0 : ℝ))
    (φ : S.flow.RegularChart) (ht : t ∈ interior φ.times) (x : φ.Carrier)
    (hit : z t = φ.toSpaceTime (x, ⟨t, interior_subset ht⟩)) :
    let f (r : ℝ) (y : φ.Carrier) := -Real.log
      (pullFun φ id (nonterminalDensity ord S.conjugate) (r,y)) -
      (n : ℝ)/2 * Real.log (4*Real.pi*(0-r)) - W
    ∃ γ : ℝ → φ.Carrier, γ t = x ∧ ∀ᶠ r in 𝓝 t, ∃ hr : r ∈ interior φ.times,
      z r = φ.toSpaceTime (γ r,⟨r,interior_subset hr⟩) ∧
        HasMFDerivAt 𝓘(ℝ) (𝓡 φ.dim) γ r
          ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (φ.metric r) (f r) (γ r))) := by
  intro f
  obtain ⟨B,U,η,hB,dη,original⟩ := native
  let V : Opens φ.Carrier := ⊤
  let x' : V := ⟨x,mem_univ _⟩
  obtain ⟨a,b,γ,mid,sub,_,start,ode⟩ :=
    closedNativeChart_exists_smooth_calibrated_characteristic S ord past n W φ V t ht x'
  have localODE := Filter.Eventually.mono (isOpen_Ioo.mem_nhds mid) (fun r hr => ode r hr)
  have eq := closedNativeChart_calibrated_characteristic_germs_agree S ord conc past n W
    B φ U V hB ht η γ (by rw [start]; exact original.self_of_nhds.choose_spec.symm.trans hit)
    dη localODE
  have smooth := closedNativeChart_calibrated_potential_smooth S ord past n W φ V
  refine ⟨fun r => (γ r).val,congrArg Subtype.val start,?_⟩
  filter_upwards [original,eq,isOpen_Ioo.mem_nhds mid] with r represented same hr
  have inner := sub hr
  have df : MDifferentiableAt (𝓡 φ.dim) 𝓘(ℝ) (f r) (γ r).val := by
    apply (DifferentialGeometry.mdifferentiableAt_subtype_iff (U := V) (x := γ r)).mp
    have slice : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (fun y : V => f r y.val) :=
      smooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun _ => ⟨inner,mem_univ _⟩)
    exact slice.mdifferentiableAt (by simp)
  refine ⟨inner,represented.choose_spec.trans same.choose_spec.choose_spec,?_⟩
  have vel := ode r hr
  change HasMFDerivAt 𝓘(ℝ) (𝓡 φ.dim) γ r ((1 : ℝ →L[ℝ] ℝ).smulRight
    (-gradientFun ((φ.metric r).restrictOpen V) (fun y : V => f r y.val) (γ r))) at vel
  rw [gradientFun_restrictOpen (φ.metric r) V (f r) (γ r) df,restrictOpenTangentField_apply] at vel
  exact (DifferentialGeometry.hasMFDerivAt_subtype_val (I := 𝓡 φ.dim) V (γ r)).comp r vel

end RicciFlow.VolumeDichotomy
