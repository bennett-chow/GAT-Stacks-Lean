/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelJointMeasurability
import RicciFlow.Bamler.MetricFlow.Lemma923ChartHeatTools
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # A classical chart germ of the prescribed forward kernel evolution -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- A bounded measurable initial datum evolves classically in any prescribed
native chart at a strictly later interior chart time. The chart representative
is the actual transition integral at every point of the slab. -/
theorem original_bounded_kernel_germ_on_prescribed_native_chart
    {I : Set ℝ} (F : MetricFlow.{u} I) (φ : F.RegularChart) (s : I)
    (f : F.Slice s → ℝ) (hf : Measurable f) (B : ℝ) (bound : ∀ x, ‖f x‖ ≤ B)
    (u : F.SpaceTime → ℝ) (values : ∀ (p : F.SpaceTime) (h : s < p.time),
      u p = ∫ z, f z ∂F.kernel s p.time h.le p.point)
    {t : ℝ} (ht : t ∈ interior φ.times) (prior : (s : ℝ) < t) :
    let v := SmoothConvergence.pullFun φ id u
    ∃ c d : ℝ, ∃ cd : c ≤ d, t ∈ Ioo c d ∧
      IsHeatOn (RealTimeInterval.closed c d cd) (leviCivitaFamily φ.metric) (fun r y => v (r,y)) ∧
      ∀ y : φ.Carrier, ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ v (t,y) := by
  intro v
  obtain ⟨l,r,mid,window⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (mem_interior_iff_mem_nhds.mp ht) (Ioi_mem_nhds prior))
  let J := Ioo l r
  have inside : J ⊆ φ.times := fun _ h => (window h).1
  let inc := inside.trans φ.times_subset
  have earlier (q : ℝ) (hq : q ∈ J) : s < (⟨q,inc hq⟩ : I) := (window hq).2
  let heat := F.heatFlowFrom s inc (fun q hq => (earlier q hq).le) f hf B bound
  have bounded (q : J) (x : F.Slice ⟨q,inc q.2⟩) : |heat.value q x| ≤ B :=
    F.abs_heatFlowFrom_value_le s inc _ f hf B bound q x
  have past (q : ℝ) (hq : q ∈ J) : ∃ p ∈ J, p < q := by
    obtain ⟨p,lp,pq⟩ := exists_between hq.1
    exact ⟨p,⟨lp,pq.trans hq.2⟩,pq⟩
  obtain ⟨c,lc,ct⟩ := exists_between mid.1
  obtain ⟨d,td,dr⟩ := exists_between mid.2
  have inner : t ∈ Ioo c d := ⟨ct,td⟩
  have cd := (ct.trans td).le
  have pde := φ.heat J inside ordConnected_Ioo past heat ⟨B,bounded⟩
    (fun q y => v (q,y)) (by
      intro q hq y
      simp only [v,SmoothConvergence.pullFun,dite_eq_left (inside hq),id_eq]
      exact values _ (earlier q hq))
    c ⟨lc,ct.trans mid.2⟩ d ⟨mid.1.trans td,dr⟩ cd
  refine ⟨c,d,cd,inner,pde,fun y => ?_⟩
  exact pde.jointSmooth.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show (t,y) ∈ Ioo c d ×ˢ (univ : Set φ.Carrier) from ⟨inner,mem_univ _⟩))

end RicciFlow.VolumeDichotomy
