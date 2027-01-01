/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceDensitySmoothness
import RicciFlow.VolumeDichotomy.ClosedRegularChartPositiveDensity
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSignedSlice

/-! # The distinguished potential on the whole native regular slice -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- At an interior time the actual distinguished density has a smooth logarithm on
the whole regular slice of each dimension, including points outside a comparison atlas. -/
theorem nativeSlice_distinguished_density_positive_and_smooth {I : Set ℝ}
    (Q : MetricFlowPair.{u} I) (hI : Q.times.OrdConnected) {t : ℝ}
    (ht : t ∈ interior Q.times) (n : ℕ) :
    let k (x : SliceManifold Q.flow t n) :=
      nonterminalDensity hI Q.conjugate (x : Q.flow.regularPart)
    (∀ x, 0 < k x) ∧ ContMDiff (𝓡 n) 𝓘(ℝ) ∞ k ∧
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun x => -Real.log (k x)) := by
  intro k
  have ambient := mem_interior_iff_mem_nhds.mp ht
  obtain ⟨l,r,⟨hlt,htr⟩,band⟩ := mem_nhds_iff_exists_Ioo_subset.mp ambient
  obtain ⟨a,hla,hat⟩ := exists_between hlt
  obtain ⟨b,htb,hbr⟩ := exists_between htr
  have pos (x : SliceManifold Q.flow t n) : 0 < k x := by
    apply nonterminalDensity_pos_of_mem_regularPart Q hI x.val.property
    · exact ⟨a,band ⟨hla,hat.trans htr⟩,x.time_val.symm ▸ hat⟩
    · exact ⟨b,band ⟨hlt.trans htb,hbr⟩,x.time_val.symm ▸ htb⟩
  have smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ k := by
    intro x
    obtain ⟨φ,⟨hφ,hd⟩,q,rfl⟩ := x.exists_eq_toSliceManifold
    have interiorTime : t ∈ interior φ.times := mem_interior_iff_mem_nhds.mpr
      (by simpa only [nhdsWithin_eq_nhds.mpr ambient] using hφ.2)
    apply (φ.isLocalDiffeomorph_toSliceManifold hφ hd q).contMDiffAt_of_comp
    have hc := closedRegularChart_density_smooth_on_interior hI Q.conjugate φ
    have hs := contMDiffOn_univ.mp (hc.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (show MapsTo (fun y : φ.Carrier => (t,y)) univ _ from fun _ _ => interiorTime))
    simpa only [Function.comp_def,SmoothConvergence.pullFun,dite_eq_left hφ.1,id_eq,k,
      RegularChart.coe_toSliceManifold] using
      hs.contMDiffAt (x := q)
  exact ⟨pos,smooth,fun x =>
    ((Real.contDiffAt_log.mpr (pos x).ne').comp_contMDiffAt (smooth x)).neg⟩

end RicciFlow.VolumeDichotomy
