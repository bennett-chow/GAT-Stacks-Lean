/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
import RicciFlow.Bamler.MetricFlow.SliceManifoldBridge
import RicciFlow.Bamler.Spacetime.FlowBox

/-! # Physical dimension on the original strict-past smooth locus -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal
universe u v
namespace Bamler.MetricFlow.SmoothConvergence

/-- Eventual physical dimension passes through the actual open convergence atlas. -/
theorem hasLocalDimension_smoothSet_of_eventually
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hc : RegularPartsCompatible P) (n : ℕ) {T : ℝ} (hT : T ∈ I none)
    (hd : ∀ᶠ k in atTop, ∀ x : (P (some k)).flow.SpaceTime,
      (x.time : ℝ) < T → (P (some k)).flow.HasLocalDimension x n)
    {z : (P none).flow.SpaceTime} (hz : z ∈ smoothSet C J hI hIn hc)
    (hzt : (z.time : ℝ) < T) : (P none).flow.HasLocalDimension z n := by
  obtain ⟨ns, hns, ι, _hι, Q, hcover, _hLF, _htrans, _hheat, _htime, hopen⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hc id strictMono_id
  have hzcover : z ∈ ⋃ a, range (Q a).lim.toSpaceTime :=
    hcover.symm ▸ (show z ∈ smoothSet C J hI hIn hc ∩
      {x | ∃ s ∈ I none, (x.time : ℝ) < s} from ⟨hz, T, hT, hzt⟩)
  obtain ⟨a, y, hy⟩ := mem_iUnion.mp hzcover
  let K := Q a
  have hyt : (y.2 : ℝ) = (z.time : ℝ) :=
    congrArg (fun x : (P none).flow.SpaceTime => (x.time : ℝ)) hy
  have hyT : (y.2 : ℝ) < T := hyt.trans_lt hzt
  have hdsub := hns.tendsto_atTop.eventually hd
  obtain ⟨k, hk, hdk⟩ := (K.eventually_embedding.and hdsub).exists
  let x := (K.chart k).toSpaceTime (K.toCarrier k y.1, ⟨y.2, hk.1 y.2.property⟩)
  obtain ⟨ψ, hψdim, _hψtime, b, hb⟩ := hdk x hyT
  have hdn : (K.chart k).dim = n :=
    (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem (K.chart k) ψ
      (hk.1 y.2.property) b.2.property hb.symm).trans hψdim
  have hlim : K.lim.dim = n :=
    (dim_eq_of_isLocalDiffeomorphAt (hk.2.2 y.1)).trans hdn
  refine ⟨K.lim, hlim, ?_, y, hy⟩
  rw [← hyt]
  exact mem_nhdsWithin_of_mem_nhds ((hopen a).mem_nhds y.2.property)

end Bamler.MetricFlow.SmoothConvergence

namespace Bamler.MetricFlow.SliceManifold

/-- A regular point of local dimension n belongs to the exact n-dimensional slice manifold. -/
theorem exists_val_eq_of_hasLocalDimension
    {I : Set ℝ} {F : MetricFlow.{u} I} {x : F.regularPart} {n : ℕ}
    (hx : F.HasLocalDimension x.val n) :
    ∃ z : SliceManifold F (x.val.time : ℝ) n, z.val = x := by
  obtain ⟨φ, hdim, _ht, ⟨a, s⟩, ha⟩ := hx
  rw [← hdim]
  exact exists_val_eq_of_toSpaceTime_eq x φ s.property ha

end Bamler.MetricFlow.SliceManifold
