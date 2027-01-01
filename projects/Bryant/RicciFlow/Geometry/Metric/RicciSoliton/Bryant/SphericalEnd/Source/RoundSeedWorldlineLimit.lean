/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.FlowBox

/-! # Fiberwise limits of genuine worldlines on an interval -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace RicciFlow.Geometry.RicciFlowSpacetime
variable {I : Set ℝ} {M : Type*} [TopologicalSpace M] {S : RicciFlowSpacetime I M}

/-- If worldlines on the same interval converge at *each* time, the resulting
curve is a worldline. No a priori continuity or joint convergence of the
limiting curve is needed. -/
theorem isWorldlineOn_of_pointwise_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {J : Set ℝ}
    (hJ : J.OrdConnected) {γ : ι → ℝ → M} {c : ℝ → M}
    (hγ : ∀ i, S.IsWorldlineOn (γ i) J) (hlim : ∀ t ∈ J, Tendsto (fun i => γ i t) l (𝓝 (c t))) :
    S.IsWorldlineOn c J := by
  classical
  let := S.t2Space
  have htime (r : ℝ) (hr : r ∈ J) : S.time (c r) = r := by
    have hc := S.continuous_time.continuousAt.tendsto.comp (hlim r hr)
    exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' (Eventually.of_forall
      (fun i => ((hγ i).time_eq hr).symm)))
  intro t ht
  obtain ⟨φ, hφ, ⟨q, s⟩, hq⟩ := S.exists_mem_range (c t)
  have hst := (φ.time_eq_of_apply_eq hq).symm.trans (htime t ht)
  obtain ⟨s, hst'⟩ := s
  change s = t at hst
  subst s
  let : Nonempty (φ.Carrier × φ.times) := ⟨(q, ⟨t, hst'⟩)⟩
  let e := φ.isOpenEmbedding.toOpenPartialHomeomorph φ
  have htarget : e.target = range φ := φ.isOpenEmbedding.toOpenPartialHomeomorph_target
  have hct : c t ∈ e.target := htarget ▸ ⟨_, hq⟩
  have hcoords := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hct)).tendsto.comp
    (hlim t ht)
  let Q := fun i => (e.symm (γ i t)).1
  have hQ : Tendsto Q l (𝓝 q) := by
    have he : e.symm (c t) = (q, ⟨t, hst'⟩) := by
      rw [← hq]
      exact φ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv φ
    simpa only [Q, he] using! hcoords.fst_nhds
  have hmem := (hlim t ht) (e.open_target.mem_nhds hct)
  have hQI : ∀ᶠ i in l, φ (Q i, ⟨t, hst'⟩) = γ i t := by
    filter_upwards [hmem] with i hi
    have hr := e.right_inv hi
    have hp : (e.symm (γ i t)).2.val = t :=
      (φ.time_eq_of_apply_eq hr).symm.trans ((hγ i).time_eq ht)
    have hh : (Q i, (⟨t, hst'⟩ : φ.times)) = e.symm (γ i t) :=
      Prod.ext rfl (Subtype.ext hp.symm)
    rw [hh]
    exact hr
  have hJI : J ⊆ I := fun r hr => (htime r hr) ▸ S.time_mem (c r)
  refine ⟨φ, hφ, q, ?_⟩
  filter_upwards [nhdsWithin_mono t hJI (φ.times_mem_nhdsWithin t hst'), self_mem_nhdsWithin]
    with r hr hrJ
  refine ⟨hr, ?_⟩
  have hchart : Tendsto (fun i => φ (Q i, ⟨r, hr⟩)) l (𝓝 (φ (q, ⟨r, hr⟩))) :=
    φ.continuous.continuousAt.tendsto.comp (hQ.prodMk_nhds tendsto_const_nhds)
  apply tendsto_nhds_unique (hlim r hrJ)
  refine hchart.congr' (hQI.mono fun i hi => ?_)
  have hsur : S.SurvivesTo (γ i t) r (γ i r) := by
    refine ⟨γ i, ?_, ?_, rfl⟩
    · rw [(hγ i).time_eq ht]
      exact (hγ i).mono (hJ.uIcc_subset ht hrJ)
    · rw [(hγ i).time_eq ht]
  exact (survivesTo_chart_of_mem_times hφ (Q i) hst' hr).unique (hi ▸ hsur)

/-- On complete spatial fibers, Cauchy control of a sequence of worldlines at
each time therefore supplies an actual continuing worldline. The spatial
fiber maps need only be continuous into the genuine spacetime topology. -/
theorem exists_worldline_of_fiberwise_cauchy {J : Set ℝ} (hJ : J.OrdConnected)
    {γ : ℕ → ℝ → M} (hγ : ∀ i, S.IsWorldlineOn (γ i) J)
    (X : J → Type*) [∀ t, MetricSpace (X t)] [∀ t, CompleteSpace (X t)]
    (j : ∀ t, X t → M) (hj : ∀ t, Continuous (j t))
    (x : ∀ t, ℕ → X t) (hx : ∀ t i, j t (x t i) = γ i t)
    (hC : ∀ t, CauchySeq (x t)) :
    ∃ c : ℝ → M, S.IsWorldlineOn c J ∧
      ∀ t ∈ J, Tendsto (fun i => γ i t) atTop (𝓝 (c t)) := by
  classical
  choose y hy using fun t => cauchySeq_tendsto_of_complete (hC t)
  let c := fun r => if hr : r ∈ J then j ⟨r, hr⟩ (y ⟨r, hr⟩) else γ 0 r
  have hlim (t : ℝ) (ht : t ∈ J) : Tendsto (fun i => γ i t) atTop (𝓝 (c t)) := by
    simp only [c, dite_eq_left ht]
    exact ((hj ⟨t, ht⟩).continuousAt.tendsto.comp (hy ⟨t, ht⟩)).congr'
      (Eventually.of_forall (hx ⟨t, ht⟩))
  exact ⟨c, isWorldlineOn_of_pointwise_tendsto hJ hγ hlim, hlim⟩

end RicciFlow.Geometry.RicciFlowSpacetime
