/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedPhysicalRate

/-! # A common good time for an entire countable atlas of regular endpoints -/
noncomputable section
open Set Filter MeasureTheory Topology Asymptotics Manifold Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair DifferentialGeometry
open scoped Topology Asymptotics NNReal ENNReal Manifold ContDiff
namespace BryantBlueprint
universe u
open SphericalEnd
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

private theorem exists_marked_time_in_round_slab (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) {a b : ℝ} (hab : a < b) (hb : b ≤ 0) :
    ∃ t ∈ Ioo a b, Nonempty (RoundSliceMarking V t) := by
  obtain ⟨t,ht,hm⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr hab))
    (ae_restrict_of_ae (ae_nonempty_roundSliceMarking hq e))
  exact ⟨t,ht,hm (ht.2.trans_le hb)⟩

private theorem countable_component_representatives (φ : V.flow.RegularChart) :
    ∃ D : Set φ.Carrier, D.Countable ∧ ∀ x, ∃ p ∈ D, x ∈ connectedComponent p := by
  let : LocallyConnectedSpace φ.Carrier := ChartedSpace.locallyConnectedSpace (Euc φ.dim) _
  let : SecondCountableTopology φ.Carrier := ChartedSpace.secondCountable_of_sigmaCompact
    (Euc φ.dim) _
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense φ.Carrier
  refine ⟨D,hD,fun x => ?_⟩
  obtain ⟨p,hp,hp'⟩ := hd.inter_open_nonempty (connectedComponent x) isOpen_connectedComponent
    ⟨x,mem_connectedComponent⟩
  exact ⟨p,hp',connectedComponent_eq hp ▸ mem_connectedComponent⟩

private theorem ae_displacement_on_subslab (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    (φ ψ : V.flow.RegularChart) {a b c d : ℝ} (hb : b ≤ 0)
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hφ : Icc a b ⊆ φ.times) (hψ : Icc a b ⊆ ψ.times)
    {S : Set ℝ} (hS : MeasurableSet S) (hmark : ∀ s ∈ S, Nonempty (RoundSliceMarking V s)) :
    ∀ᵐ T ∂volume.restrict S, T ∈ Ioo c d → ∀ x y,
      regularTrackDistance φ ψ x y T < Real.sqrt (-4*d) * (Real.pi/4) →
      (fun s => regularTrackDistance φ ψ x y s - regularTrackDistance φ ψ x y T)
        =O[𝓝[S] T] (fun s => s-T) := by
  obtain ⟨X,hX,hrep⟩ := countable_component_representatives φ
  obtain ⟨Y,hY,hrep'⟩ := countable_component_representatives ψ
  let : Countable X := hX.to_subtype
  let : Countable Y := hY.to_subtype
  let W := S ∩ Icc c d
  have hW : MeasurableSet W := hS.inter measurableSet_Icc
  obtain ⟨t,ht,θ⟩ := exists_marked_time_in_round_slab hq e ((hac.trans hcd).trans hdb) hb
  let B := sliceRadius ⟨d,hdb.trans_le hb⟩*(Real.pi/4)
  have hB : 0 < B := mul_pos (sliceRadius_pos _) (by positivity)
  have h (p : X) (q : Y) := regularTrackDistance_ae_component_displacement hq e hV hI hl
    φ ψ p q hb hac hcd hdb hφ hψ ht θ.some hB le_rfl hW inter_subset_right
      (fun s hs => hmark s hs.1)
  have hgood := (ae_restrict_iff' hW).mp (ae_all_iff.mpr fun p => ae_all_iff.mpr (h p))
  filter_upwards [ae_restrict_of_ae (μ := volume) (s := S) hgood,ae_restrict_mem hS]
    with T hT hTS htime x y hxy
  obtain ⟨p,hp,hxp⟩ := hrep x
  obtain ⟨q,hq',hyq⟩ := hrep' y
  have rate := hT ⟨hTS,Ioo_subset_Icc_self htime⟩ ⟨p,hp⟩ ⟨q,hq'⟩
    ⟨x,hxp,y,hyq,hxy⟩ x hxp y hyq
  rwa [nhdsWithin_inter_of_mem' (s := S) (mem_nhdsWithin_of_mem_nhds
    (Icc_mem_nhds htime.1 htime.2))] at rate

private theorem exists_nested_rational_slabs {T : ℝ} (ht : T < 0) {U : Set ℝ} (hU : U ∈ 𝓝 T) :
    ∃ a c d b : ℚ, (a : ℝ) < c ∧ (c : ℝ) < T ∧ T < d ∧ (d : ℝ) < b ∧
      (b : ℝ) < T/2 ∧ Icc (a : ℝ) b ⊆ U := by
  obtain ⟨l,r,⟨hl,hr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have hright : T < min r (T/2) := lt_min hr (by linarith)
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hl
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn ha'
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hright
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn hb
  exact ⟨a,c,d,b,hc,hc',hd,hd',(lt_min_iff.mp hb').2,fun x hx =>
    hsub ⟨ha.trans_le hx.1,hx.2.trans_lt (lt_min_iff.mp hb').1⟩⟩

/-- In a countable regular-chart atlas of a metric-only round tangent,
there is a single full-measure set of marked times on which every sufficiently
short regular endpoint pair has first-order distance displacement. The
charts and the endpoints may be chosen after the time. The bound on length
is a fixed positive multiple of the cylindrical radius. -/
theorem ae_regularTrackDistance_atlas_displacement (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    {ι : Type*} [Countable ι] (Φ : ι → V.flow.RegularChart)
    {S : Set ℝ} (hS : MeasurableSet S) (hmark : ∀ s ∈ S, Nonempty (RoundSliceMarking V s)) :
    ∀ᵐ T ∂volume.restrict S, T < 0 → ∀ i j, (Φ i).times ∈ 𝓝 T → (Φ j).times ∈ 𝓝 T →
      ∀ x y, regularTrackDistance (Φ i) (Φ j) x y T < Real.sqrt (-2*T) * (Real.pi/4) →
      (fun s => regularTrackDistance (Φ i) (Φ j) x y s - regularTrackDistance (Φ i) (Φ j) x y T)
        =O[𝓝[S] T] (fun s => s-T) := by
  let Good := fun (i j : ι) (a c d b : ℚ) (T : ℝ) =>
    (b : ℝ) ≤ 0 → (a : ℝ) < c → (c : ℝ) < d → (d : ℝ) < b →
      Icc (a : ℝ) b ⊆ (Φ i).times → Icc (a : ℝ) b ⊆ (Φ j).times → T ∈ Ioo (c : ℝ) d →
      ∀ x y, regularTrackDistance (Φ i) (Φ j) x y T < Real.sqrt (-4*(d : ℝ))*(Real.pi/4) →
      (fun s => regularTrackDistance (Φ i) (Φ j) x y s - regularTrackDistance (Φ i) (Φ j) x y T)
        =O[𝓝[S] T] (fun s => s-T)
  have hg (i j : ι) (a c d b : ℚ) : ∀ᵐ T ∂volume.restrict S, Good i j a c d b T := by
    by_cases hh : (b : ℝ) ≤ 0 ∧ (a : ℝ) < c ∧ (c : ℝ) < d ∧ (d : ℝ) < b ∧
        Icc (a : ℝ) b ⊆ (Φ i).times ∧ Icc (a : ℝ) b ⊆ (Φ j).times
    · obtain ⟨hb,ha,hc,hd,hi,hj⟩ := hh
      filter_upwards [ae_displacement_on_subslab hq e hV hI hl (Φ i) (Φ j)
        hb ha hc hd hi hj hS hmark] with T hT
      exact fun _ _ _ _ _ _ => hT
    exact ae_of_all _ (fun _ hb ha hc hd hi hj => (hh ⟨hb,ha,hc,hd,hi,hj⟩).elim)
  have hall := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun a =>
    ae_all_iff.mpr (fun c => ae_all_iff.mpr (fun d => ae_all_iff.mpr (hg i j a c d))))))
  filter_upwards [hall] with T hT hneg i j hi hj x y hxy
  obtain ⟨a,c,d,b,ha,hc,hd,hb,hbT,hsub⟩ := exists_nested_rational_slabs hneg (inter_mem hi hj)
  apply hT i j a c d b (by linarith only [hbT,hneg]) ha (hc.trans hd) hb
    (hsub.trans inter_subset_left) (hsub.trans inter_subset_right) ⟨hc,hd⟩ x y
  exact hxy.trans_le (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hb,hbT]))
    (by positivity))

end BryantBlueprint
