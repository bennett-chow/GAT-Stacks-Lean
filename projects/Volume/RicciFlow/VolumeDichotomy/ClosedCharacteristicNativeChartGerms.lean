/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNativeField
import RicciFlow.VolumeDichotomy.ClosedCompatibleCharacteristicGerms
import RicciFlow.VolumeDichotomy.NativeLimitWorldlines
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRestrict

/-! # The same physical characteristic in arbitrary native regular charts -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Canonical physical characteristic germs are independent of the native
chart, including comparison charts lifted from a smaller time window. Both
use the same distinguished measure and the same entropy calibration. -/
theorem closedNativeChart_calibrated_characteristic_germs_agree {I : Set ℝ}
    (R : MetricFlowPair.{u} I) (hI : R.times.OrdConnected) {H : ℝ≥0}
    (conc : R.flow.IsHConcentrated H) (past : R.times ⊆ Iio (0 : ℝ))
    (n : ℕ) (W : ℝ) (A B : R.flow.RegularChart)
    (U : Opens A.Carrier) (V : Opens B.Carrier) {t : ℝ}
    (hA : t ∈ interior A.times) (hB : t ∈ interior B.times)
    (γ : ℝ → U) (η : ℝ → V)
    (hit : A.toSpaceTime ((γ t).val, ⟨t, interior_subset hA⟩) =
      B.toSpaceTime ((η t).val, ⟨t, interior_subset hB⟩)) :
    let v := nonterminalDensity hI R.conjugate
    let f (q : ℝ) (y : U) := -Real.log (pullFun A id v (q,y.val)) -
      (n : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    let g (q : ℝ) (z : V) := -Real.log (pullFun B id v (q,z.val)) -
      (n : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    (∀ᶠ r in 𝓝 t, HasMFDerivAt 𝓘(ℝ) (𝓡 A.dim) γ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun ((A.metric r).restrictOpen U) (f r) (γ r)))) →
    (∀ᶠ r in 𝓝 t, HasMFDerivAt 𝓘(ℝ) (𝓡 B.dim) η r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun ((B.metric r).restrictOpen V) (g r) (η r)))) →
    ∀ᶠ r in 𝓝 t, ∃ (ha : r ∈ A.times) (hb : r ∈ B.times),
      A.toSpaceTime ((γ r).val,⟨r,ha⟩) = B.toSpaceTime ((η r).val,⟨r,hb⟩) := by
  intro v f g first second
  let C := RegularChart.restrictOpen A U A.times Subset.rfl A.ordConnected_times
    (fun _ _ => self_mem_nhdsWithin)
  let D := RegularChart.restrictOpen B V B.times Subset.rfl B.ordConnected_times
    (fun _ _ => self_mem_nhdsWithin)
  have c : t ∈ C.openTimes := ⟨interior_subset hA,mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp hA)⟩
  have d : t ∈ D.openTimes := ⟨interior_subset hB,mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp hB)⟩
  have compat := RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
    (transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
      conc) C D
  have window : R.times ∈ 𝓝 t :=
    mem_interior_iff_mem_nhds.mp (interior_mono A.times_subset hA)
  have dg : ∀ᶠ r in 𝓝 t, ∀ z, MDifferentiableAt (𝓡 B.dim) 𝓘(ℝ) (g r) z := by
    have potential := closedNativeChart_calibrated_potential_smooth R hI past n W B V
    filter_upwards [isOpen_interior.mem_nhds hB] with r hr
    have smooth : ContMDiff (𝓡 B.dim) 𝓘(ℝ) ∞ (g r) :=
      potential.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun _ => ⟨hr,mem_univ _⟩)
    exact fun z => smooth.mdifferentiableAt (by simp)
  have reg :=
    (closedNativeChart_calibrated_characteristic_field_smooth R hI past n W B V).contMDiffAt
    ((isOpen_interior.prod isOpen_univ).mem_nhds (show (t,η t) ∈
      interior B.times ×ˢ (univ : Set V) from ⟨hB,mem_univ _⟩))
  have eq := closedRegularChart_characteristic_germs_agree
    C.toRegularPartChart D.toRegularPartChart
    compat window c d γ η (Subtype.ext hit) f g (by
      intro r hr hs y z hyz
      have val : A.toSpaceTime (y.val,⟨r,hr.1⟩) =
        B.toSpaceTime (z.val,⟨r,hs.1⟩) := congrArg Subtype.val hyz
      have ra : r ∈ A.times := hr.1
      have rb : r ∈ B.times := hs.1
      simp only [f, g, SmoothConvergence.pullFun, dite_eq_left ra, dite_eq_left rb, id_eq, val]) dg
    (reg.of_le (by simp)) first second
  filter_upwards [eq] with r er
  obtain ⟨hr,hs,coord⟩ := er
  exact ⟨hr.1,hs.1,congrArg Subtype.val coord⟩


end RicciFlow.VolumeDichotomy
