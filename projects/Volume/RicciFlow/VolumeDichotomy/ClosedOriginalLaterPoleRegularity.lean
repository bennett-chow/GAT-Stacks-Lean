/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalForwardRegularKernel
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCompactMass

/-! # Later-pole smoothness at arbitrary pairs of regular chart points -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Choose buffered time intervals around a regular pole, strictly after the earlier
time and strictly before the upper time of the model. -/
theorem closedRegularChart_exists_buffered_pole_window {J : Set ℝ} {s d h : ℝ}
    (hd : d ∈ interior J) (prior : s < d) (upper : d < h) :
    ∃ l₀ r₀ l r : ℝ, l ∈ Ioo l₀ r₀ ∧ r ∈ Ioo l₀ r₀ ∧ l < r ∧ s ≤ l₀ ∧
      r₀ < h ∧ d ∈ Ioo l r ∧ Ioo l₀ r₀ ⊆ J := by
  let U := interior J ∩ Ioo s h
  have adm : U ∈ 𝓝 d := (isOpen_interior.inter isOpen_Ioo).mem_nhds ⟨hd,prior,upper⟩
  obtain ⟨lo,hi,mem,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp adm
  obtain ⟨l₀,hlo,ld⟩ := exists_between mem.1
  obtain ⟨r₀,dr,rhi⟩ := exists_between mem.2
  obtain ⟨l,h₁,h₂⟩ := exists_between ld
  obtain ⟨r,h₃,h₄⟩ := exists_between dr
  have left := (sub (show l₀ ∈ Ioo lo hi from ⟨hlo,ld.trans mem.2⟩)).2.1
  have right := (sub (show r₀ ∈ Ioo lo hi from ⟨mem.1.trans dr,rhi⟩)).2.2
  exact ⟨l₀,r₀,l,r,⟨h₁,h₂.trans dr⟩,⟨ld.trans h₃,h₄⟩,h₂.trans h₃,left.le,right,⟨h₂,h₃⟩,
    fun q hq => interior_subset (sub ⟨hlo.trans hq.1,hq.2.trans rhi⟩).1⟩

namespace ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- At every pair of ordered interior regular points the actual kernel with the earlier
point fixed is jointly smooth in the later time and position on the chosen open chart. -/
theorem original_regular_chart_kernel_smooth_at_later_pole {a b : ℝ} (hb : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) {s d : ℝ} (hs : s ∈ interior A.lim.times) (hd : d ∈ interior B.lim.times)
    (prior : s < d) (y : A.lim.Carrier) (W : Opens B.lim.Carrier) (x : W) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let Y := A.lim.toSpaceTime (y,⟨s,interior_subset hs⟩)
    let k := pullFun B.lim id (fun z => R.flow.regularPartHeatKernel z Y)
    ContMDiffAt (𝓘(ℝ).prod (𝓡 B.lim.dim)) 𝓘(ℝ) ∞ (fun z : ℝ × W => k (z.1,z.2.val))
      (d,x) := by
  intro R Y k
  let : Nonempty W := ⟨x⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 B.lim.dim) W.isOpen)
  obtain ⟨j,all⟩ := P.original_window_compact_mass_on_prescribed_maps hb htimes σ hσ A
  obtain ⟨c,_,seq,maps⟩ := all s hs ⊤ ⟨y,trivial⟩
  have dh := ((htimes none).le (B.lim.times_subset (interior_subset hd))).2.trans_le hb
  obtain ⟨l₀,r₀,l,r,hl,hr,hlr,hsl,hrh,mid,wide⟩ :=
    closedRegularChart_exists_buffered_pole_window hd prior dh
  have smooth := (P.original_window_ordinary_kernel_forward_caloric hb htimes σ hσ A
    (fun i => i+j) (fun _ _ h => Nat.add_lt_add_right h j) s hs y c seq maps B W
    hl hr hlr hsl hrh wide ⟨y,c.contains⟩).1
  exact (smooth.contMDiffAt ((isOpen_Ioo.prod W.isOpen).mem_nhds ⟨mid,x.property⟩)).comp (d,x)
    (contMDiffAt_fst.prodMk (contMDiff_subtype_val.contMDiffAt.comp (d,x) contMDiffAt_snd))

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
