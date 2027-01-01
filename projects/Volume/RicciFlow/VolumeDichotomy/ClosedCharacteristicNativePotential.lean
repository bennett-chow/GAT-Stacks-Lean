/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceDensitySmoothness
import RicciFlow.VolumeDichotomy.ClosedRegularChartPositiveDensity

/-! # The calibrated distinguished potential in every native regular chart -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- Joint smoothness of the actual calibrated potential is local to a native
regular chart. It does not require that chart to belong to a chosen comparison
atlas. The dimension coefficient and entropy anchor are the same fixed numbers
in every chart. -/
theorem closedNativeChart_calibrated_potential_smooth {I : Set ℝ}
    (S : MetricFlowPair.{u} I) (ord : S.times.OrdConnected)
    (past : S.times ⊆ Iio (0 : ℝ)) (n : ℕ) (W : ℝ)
    (φ : S.flow.RegularChart) (V : Opens φ.Carrier) :
    let f (q : ℝ) (y : V) := -Real.log
      (pullFun φ id (nonterminalDensity ord S.conjugate) (q,y.val)) -
      (n : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
    ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞
      (fun p : ℝ × V => f p.1 p.2) (interior φ.times ×ˢ univ) := by
  intro f
  have density := (closedRegularChart_density_smooth_on_interior ord S.conjugate φ).comp
    (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn
    (show MapsTo (fun p : ℝ × V => (p.1,p.2.val)) (interior φ.times ×ˢ univ)
      {q : ℝ × φ.Carrier | q.1 ∈ interior φ.times} from fun _ hp => hp.1)
  intro p hp
  obtain ⟨a,b,⟨left,right⟩,band⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds hp.1)
  obtain ⟨s,as',sp⟩ := exists_between left
  obtain ⟨t,pt,tb⟩ := exists_between right
  have memTime := interior_subset hp.1
  have positive : 0 < pullFun φ id (nonterminalDensity ord S.conjugate) (p.1,p.2.val) := by
    simp only [SmoothConvergence.pullFun,dite_eq_left memTime,id_eq]
    apply nonterminalDensity_pos_of_mem_regularPart S ord
      ⟨φ,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp.1),
        (p.2.val,⟨p.1,memTime⟩),rfl⟩
    · exact ⟨s,φ.times_subset (interior_subset (band ⟨as',sp.trans right⟩)),sp⟩
    · exact ⟨t,φ.times_subset (interior_subset (band ⟨left.trans pt,tb⟩)),pt⟩
  have logDensity := (Real.contDiffAt_log.mpr positive.ne').comp_contMDiffWithinAt
    (f := fun q : ℝ × V => pullFun φ id (nonterminalDensity ord S.conjugate)
      (q.1,q.2.val)) (density p hp)
  have agePositive : 0 < 4*Real.pi*(0-p.1) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr (past (φ.times_subset memTime)))
  have smoothAge : ContMDiffWithinAt (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞
      (fun q : ℝ × V => 4*Real.pi*(0-q.1)) (interior φ.times ×ˢ univ) p :=
    contMDiffWithinAt_const.mul (contMDiffWithinAt_const.sub contMDiffWithinAt_fst)
  have age := (Real.contDiffAt_log.mpr agePositive.ne').comp_contMDiffWithinAt
    (f := fun q : ℝ × V => 4*Real.pi*(0-q.1))
    smoothAge
  exact (logDensity.neg.sub (contMDiffWithinAt_const.mul age)).sub contMDiffWithinAt_const

end RicciFlow.VolumeDichotomy
