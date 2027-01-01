/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFullMassAtlasEntropy
import RicciFlow.VolumeDichotomy.ClosedOriginalNashTimeMeasurability
import RicciFlow.VolumeDichotomy.ClosedOriginalJointPoleRepresentatives
import RicciFlow.Bamler.Entropy.Signs
import Mathlib.Topology.Order.MonotoneConvergence

/-! # The finite pointed Nash entropy at age zero on the original limit

See Bamler III, arXiv v2, the definition immediately before
`Thm_Nash_on_tangent_cones`. The time variable below approaches the given pole from the past.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- The four-dimensional entropy uses the actual pole kernel, including its mass away
from an individual chart. Its argument is the earlier time on the original clock. -/
def ambientPointedNashBefore {h : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (full : Q.times = Iic h) (z : Q.flow.SpaceTime) (r : Iio (z.time : ℝ)) : ℝ :=
  let s : Q.times := ⟨r,full.ge ((show (r : ℝ) < z.time from r.2).le.trans (Q.subset z.time.2))⟩
  (∫ y, -Real.log (Q.flow.regularPartHeatKernel z ⟨s,y⟩) -
    2 * Real.log (4 * Real.pi * ((z.time : ℝ) - r)) ∂Q.flow.kernel s z.time r.2.le z.point) - 2

namespace ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Nonpositivity on an ordinary row throughout its genuine time interval,
including the bottom face. -/
theorem original_pointed_nash_nonpos (i : ℕ) {s t : ℝ}
    (start : -((P.depth i : ℝ) + 1) ≤ s) (age : s < t) (endTime : t ≤ h) (x : N) :
    pointedNashEntropy (P.metric i) (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth) s t x ≤ 0 := by
  let l := -((P.depth i : ℝ) + 1)
  have lh : l < h := (start.trans_lt age).trans_le endTime
  let S := toSolutionOn (P.metric i) (closedPoleSlab (P.depth i) h hh)
  have sol : IsSolutionOn S := (P.ricciFlow i).isSolutionOn_closed lh Subset.rfl
  have ker := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
    ordConnected_Icc (P.ricciFlow i).locallySmooth (c := l) (left_mem_Icc.mpr lh.le)
    h (right_mem_Icc.mpr lh.le) lh.le
  have hτ : t - s ∈ Ioc (0 : ℝ) (t - l) := ⟨sub_pos.mpr age,sub_le_sub_left start _⟩
  simpa only [S,SolutionOn.family_metric,toSolutionOn,sub_sub_cancel] using
    pointedNashEntropy_nonpos S sol ker ((P.ricciFlow i).locallySmooth l
      (left_mem_Icc.mpr lh.le) h (right_mem_Icc.mpr lh.le) lh.le) endTime
      (Ioo_subset_Ioo le_rfl endTime) (Icc_subset_Icc le_rfl endTime) hτ x

include P in
/-- At every strict-past pole the ambient entropy increases in the earlier time, stays
nonpositive, and converges to its finite supremum as the age tends to zero. -/
theorem original_ambient_nash_has_zero_age_limit
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (z : Q.flow.SpaceTime) (hz : (z.time : ℝ) < h) :
    let A := ambientPointedNashBefore Q full z
    Monotone A ∧ (∀ s, A s ≤ 0) ∧ (⨆ s, A s) ≤ 0 ∧ Tendsto A atTop (𝓝 (⨆ s, A s)) := by
  intro A
  have hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)) :=
    dim.symm ▸ conc
  let x : (P.originalOpenPairs none).flow.SpaceTime := ⟨⟨z.time,hz,z.time.2⟩,z.point⟩
  have idz : P.originalOpenPoint none x = z := by cases z; rfl
  obtain ⟨σ,hσ,limit⟩ := P.exists_original_rows_with_physical_pointed_nash_entropy
    dim full pole conc h17 hthree
  obtain ⟨_,xs,_,_,hx,_⟩ := P.original_joint_representatives_on_prescribed_rows hH σ hσ x
  let T (i : ℕ) := ((xs i).time : ℝ)
  let pt (i : ℕ) : N := (xs i).point.val
  have times : Tendsto T atTop (𝓝 (z.time : ℝ)) :=
    ((P.originalOpenComparison.reindex (Option.map σ)).pointConvergesWithin_iff _ _ _).mp hx |>.1
  have endTime (i : ℕ) : T i ≤ h := (xs i).time.2.2.2
  have val (r : Iio (z.time : ℝ)) : Tendsto (fun i => pointedNashEntropy (P.metric (σ i))
      (heatKernelOverOfLocallySmooth _ ordConnected_Icc (P.ricciFlow (σ i)).locallySmooth)
      r (T i) (pt i)) atTop (𝓝 (A r)) := by
    let a : (P.originalOpenPairs none).times := ⟨r,r.2.trans hz,full.ge
      ((show (r : ℝ) < z.time from r.2).le.trans (Q.subset z.time.2))⟩
    have p := (limit x xs ∅ hx a r.2).1.2
    simp only [idz,dim,Nat.cast_ofNat] at p
    norm_num only at p
    exact p
  have mono : Monotone A := by
    intro r s hrs
    let f (v : Icc (r : ℝ) (s : ℝ)) := A ⟨v,v.2.2.trans_lt s.2⟩
    have late : ∀ᶠ i in atTop, (s : ℝ) < T i ∧ T i ≤ h :=
      (times.eventually (Ioi_mem_nhds s.2)).mono fun i after => ⟨after,endTime i⟩
    have order := (P.original_pointed_nash_limit_monotone_on_band σ hσ.tendsto_atTop T pt late f
      (fun v => val ⟨v,v.2.2.trans_lt s.2⟩)).1
    exact @order ⟨r,le_rfl,hrs⟩ ⟨s,hrs,le_rfl⟩ hrs
  have upper (r : Iio (z.time : ℝ)) : A r ≤ 0 := by
    apply le_of_tendsto (val r)
    have deep := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (P.depth_tendsto.comp hσ.tendsto_atTop)).eventually (eventually_ge_atTop (-(r : ℝ)))
    filter_upwards [deep,times.eventually (Ioi_mem_nhds r.2)] with i hi after
    apply P.original_pointed_nash_nonpos (σ i) ?_ after (endTime i) (pt i)
    change -(r : ℝ) ≤ (P.depth (σ i) : ℝ) at hi
    linarith
  have bound : BddAbove (range A) := ⟨0,fun _ ⟨r,hr⟩ => hr ▸ upper r⟩
  exact ⟨mono,upper,ciSup_le upper,tendsto_atTop_ciSup mono bound⟩

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
