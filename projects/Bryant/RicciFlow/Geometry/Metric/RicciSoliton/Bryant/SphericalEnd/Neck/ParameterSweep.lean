/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.LevelNeckSweep
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.CenterScaleEscape

/-! # Covering spatial infinity by a one-parameter family of level collars -/

open Set Filter Metric Topology
open scoped Topology
noncomputable section
namespace BryantBlueprint.SphericalEnd

variable {X : Type*} [MetricSpace X]

/-- The marked collar data used by the topological covering argument. -/
structure SweepingLevelCollar (R f : X → ℝ) (z : X) (r L b η : ℝ) where
  collar : RoundLink × ℝ → X
  embedding : IsOpenEmbedding collar
  short : collarBand collar ⊆ ball z r
  capture : ball z (6*r) ⊆ openCollarBand collar b
  observed : openCollarBand collar b ⊆ ball z L
  scalar : ∀ x ∈ openCollarBand collar b, R x < η
  level : ∀ y, f (collar (y,0)) = f z
  compactSide : ¬ IsConnected (levelNeckCollar collar embedding).complement →
    IsCompact (closure (levelNeckCollar collar embedding).negativeSide) ∨
      IsCompact (closure (levelNeckCollar collar embedding).positiveSide)

/-- Escaping spatial points are observed in center balls along escaping times.
Local overlap and the compact side of each separating level give the covering;
compact ranges of times cannot account for the escaping sampled points. -/
theorem exists_observing_times_of_level_collars [ProperSpace X] [NoncompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] (R f : X → ℝ)
    (hRc : Continuous R) (hR : ∀ x, 0 < R x) (hf : Continuous f)
    {C : ℝ} (hC : 0 < C) (hmark : ∀ x, IsLocalExtr f x → R x = C)
    (z : ℝ → X) {c η : ℝ → ℝ} (hc : Continuous c) (hp : ∀ᶠ t in atTop, 0 < c t)
    (hη : Tendsto η atTop (𝓝 0)) {a r L b : ℝ} (hr : 0 < r) (har : a ≤ r) (hb : 1 < b)
    (hover : ∀ᶠ i in atTop, ∀ᶠ j in 𝓝 i,
      (ball (z i) (a / c i) ∩ ball (z j) (a / c j)).Nonempty)
    (hneck : ∀ᶠ t in atTop, Nonempty (SweepingLevelCollar R f (z t) (r / c t) (L / c t) b (η t)))
    {p : ℕ → X} (hesc : Tendsto p atTop (cocompact X)) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ᶠ n in atTop, p n ∈ ball (z (t n)) (L / c (t n)) := by
  classical
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hneck.and (hp.and ((hη.eventually_lt_const hC).and hover)))
  let : PreconnectedSpace (Ici T) := Subtype.preconnectedSpace isPreconnected_Ici
  let u : Ici T → ℝ := Subtype.val
  let z' := z ∘ u
  let r' := fun i : Ici T => r / c (u i)
  let R' := fun i : Ici T => L / c (u i)
  have hpos (i : Ici T) : 0 < c (u i) := (hT i i.2).2.1
  have hr' : Continuous r' := continuous_const.div (hc.comp continuous_subtype_val)
    (fun i => (hpos i).ne')
  have hR' : Continuous R' := continuous_const.div (hc.comp continuous_subtype_val)
    (fun i => (hpos i).ne')
  have hov (i : Ici T) : ∀ᶠ j in 𝓝 i, (ball (z' i) (r' i) ∩ ball (z' j) (r' j)).Nonempty := by
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually (hT i i.2).2.2.2]
      with j hj
    exact hj.mono (inter_subset_inter (ball_subset_ball (div_le_div_of_nonneg_right har
      (hpos i).le)) (ball_subset_ball (div_le_div_of_nonneg_right har (hpos j).le)))
  let N (i : Ici T) := (hT (u i) i.2).1.some
  have hsc (ε : ℝ) (hε : 0 < ε) : ∃ i : Ici T, ∀ x ∈ collarBand (N i).collar, R x < ε := by
    obtain ⟨i,hi,hi'⟩ := ((eventually_ge_atTop T).and (hη.eventually_lt_const hε)).exists
    refine ⟨⟨i,hi⟩, fun x hx => ((N ⟨i,hi⟩).scalar x ?_).trans hi'⟩
    obtain ⟨q,hq,hq'⟩ := hx
    exact ⟨q,⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2]⟩,hq'⟩
  let i₀ : Ici T := ⟨T,mem_Ici.mpr le_rfl⟩
  obtain ⟨K,hK,hcover,_⟩ := exists_cover_and_level_caps_of_compact_side i₀
    (fun i => (N i).collar) (fun i => (N i).embedding) (fun i => (N i).compactSide) (fun _ => b)
    (fun _ => zero_lt_one.trans hb) z' r' hr' (fun i => div_pos hr (hpos i)) (fun i => (N i).short)
    (fun i => (N i).capture) hov R f hRc hR hf hsc (fun i => ⟨f (z' i),(N i).level⟩) hmark
    (fun i x hx => ((N i).scalar x hx).trans (hT i i.2).2.2.1)
  let U := fun i : Ici T => openCollarBand (N i).collar b
  let t (n : ℕ) := if h : ∃ i : Ici T, p n ∈ U i then h.choose else i₀
  have hsample : ∀ᶠ n in atTop, p n ∈ U (t n) := by
    filter_upwards [hesc.eventually hK.compl_mem_cocompact] with n hn
    have hh : ∃ i : Ici T, p n ∈ U i := mem_iUnion.mp (hcover hn)
    simpa only [t,dite_eq_left hh] using hh.choose_spec
  have hobs := hsample.mono (fun n hn => (N (t n)).observed hn)
  have he := tendsto_parameters_of_escaping_center_balls z' r' R' hr' hR' hov hesc hobs
  have hu : Tendsto u (cocompact (Ici T)) atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    have hK : IsCompact (u ⁻¹' Icc T b) :=
      isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
    filter_upwards [hK.compl_mem_cocompact] with q hq
    exact le_of_not_gt fun hl => hq ⟨q.2,hl.le⟩
  exact ⟨u ∘ t,hu.comp he,hobs⟩

end BryantBlueprint.SphericalEnd
