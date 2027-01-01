/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceLiftNearSplit

/-! # (NL-0) the base point lifts near `z`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4798–4802), citing
Bamler II (arXiv:2008.09298v2), Theorem 9.21(c). The child (NL-0)
`RegularStarBoxSliceLiftBaseStatement` (`RegularStarBoxSliceLiftNearSplit.lean`).

As in `regularStarBoxBase`: `z = K_j.lim(p_z, s)` with `p_z ∈ int Q_j`, `s ∈ (α_j, β_j)`, and the
placement lemma `exists_coords_of_pointConvergesWithin` writes
`X'_{ms k} = (K_j.chart k)(ψ(q_k), τ_k)` with `(q_k, τ_k) → (p_z, s)`. The parabolic ball
`P(z; ε)` of `R^∞` contains the open set of worldline points `y(r)`, `y ∈ B(z, ε)`,
`r ∈ (t(z) - ε², t(z) + ε²)` (`isOpen_flowedSliceBall_Ioo`), which is a neighbourhood of `z` in
space-time (the regular part is open); its preimage under the limit chart is a neighbourhood of
`(p_z, s)`, so `K_j.lim(q_k, τ_k) ∈ P(z; ε)` for large `k`.

Main results:
* `regularStarBoxSliceLiftBase` : (NL-0) proved;
* `regularStarBoxSliceLiftNear_of_stepChildren` : (ii-a) ⇐ (NL-1) + (T-a) + (T-b);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLiftStepChildren` :
  B1-iii ⇐ (NL-1) + (ii-b) + (T-a) + (T-b).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal Manifold

universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(NL-0) proved.** `z ∈ P(z; s₁)` is `K_j.lim(p_z, s)` with `p_z ∈ int Q_j`,
`s ∈ (α_j, β_j)`; placement gives `X'_{ms k} = (K_j.chart k)(ψ(q_k), τ_k)` with
`(q_k, τ_k) → (p_z, s)`. Eventually `q_k ∈ Q_j`, `τ_k ∈ (α_j, β_j)`, `τ_k` is a relatively
interior stage chart time (a ball around `s` lies in the limit chart times, eventually inside the
stage chart times), and `K_j.lim(q_k, τ_k)` lies in the open set of worldline points of
`B(z, ε)` over `(t(z) - ε², t(z) + ε²)`, a neighbourhood of `z` inside `P(z; ε)`. -/
theorem regularStarBoxSliceLiftBase : RegularStarBoxSliceLiftBaseStatement.{u} := by
  intro I P A C W H hS hIn z θ _ ha hb s' _ _ hun _ _ X' hX' s'' s₁ hs'' hs''₁ _ ms hms m K Q α β _
    hαβ _ hcov ε hε
  obtain ⟨hz, -⟩ := hun
  set R := regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' none
  have hzP : z ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible'
      none z s₁ := by
    rw [regularParabolicBall, dite_eq_left hz]
    exact ⟨⟨z, hz⟩, R.mem_parabolicNbhd.2 ⟨⟨z, hz⟩, R.mem_sliceBall_self (by linarith),
      R.time ⟨z, hz⟩, ⟨sub_le_self _ (sq_nonneg _), le_add_of_nonneg_right (sq_nonneg _)⟩,
      R.survivesTo_self _⟩, rfl⟩
  obtain ⟨j, p, hpQ, s, hsαβ, hs, hpz⟩ := hcov z hzP
  obtain ⟨a₀, ha₀, ha₀'⟩ := ha
  obtain ⟨b₀, hb₀, hb₀'⟩ := hb
  have hzs : (z.time : ℝ) = s := by rw [← hpz]; rfl
  have hInhds : (P none).times ∈ 𝓝 s :=
    mem_of_superset (Ioo_mem_nhds (a := a₀) (b := b₀) (by nlinarith [sq_nonneg θ])
      (by nlinarith [sq_nonneg θ]))
      ((Ioo_subset_Icc_self).trans ((hS.ordConnected_times none).out ha₀ hb₀))
  have hlim : (K j).lim.times ∈ 𝓝 s := by
    have h1 : (K j).lim.times ∈ 𝓝[(P none).times] s := ((hαβ j) (Ioo_subset_Icc_self hsαβ)).2
    rwa [nhdsWithin_eq_nhds.2 hInhds] at h1
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hlim
  -- the open neighbourhood of `z` inside `P(z; ε)`
  set O : Set (P none).flow.regularPart := {w | ∃ y ∈ R.sliceBall ⟨z, hz⟩ ε,
    ∃ r ∈ Ioo (R.time ⟨z, hz⟩ - ε ^ 2) (R.time ⟨z, hz⟩ + ε ^ 2), R.SurvivesTo y r w} with hOdef
  have hO : IsOpen O := R.isOpen_flowedSliceBall_Ioo _ _ _ _
  have hε2 : 0 < ε ^ 2 := by positivity
  have hzO : (⟨z, hz⟩ : (P none).flow.regularPart) ∈ O :=
    ⟨⟨z, hz⟩, R.mem_sliceBall_self hε, R.time ⟨z, hz⟩, ⟨by linarith, by linarith⟩,
      R.survivesTo_self _⟩
  have hOP : Subtype.val '' O ⊆ regularParabolicBall hS.ordConnected_times hIn
      hS.regularPartsCompatible' none z ε := by
    rw [regularParabolicBall, dite_eq_left hz]
    refine image_mono ?_
    rintro w ⟨y, hy, r, hr, hyr⟩
    exact R.mem_parabolicNbhd.2 ⟨y, hy, r, Ioo_subset_Icc_self hr, hyr⟩
  have hU : Subtype.val '' O ∈ 𝓝 z :=
    ((P none).flow.isOpen_regularPart.isOpenMap_subtype_val _ hO).mem_nhds ⟨_, hzO, rfl⟩
  have hV : (K j).lim.toSpaceTime ⁻¹' (Subtype.val '' O) ∈ 𝓝 (p, ⟨s, hs⟩) :=
    (K j).lim.isOpenEmbedding_toSpaceTime.continuous.continuousAt.preimage_mem_nhds
      (by rw [hpz]; exact hU)
  have hind : Topology.IsInducing
      (fun c : (K j).lim.Carrier × (K j).lim.times => (c.1, (c.2 : ℝ))) :=
    Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  rw [hind.nhds_eq_comap] at hV
  obtain ⟨V', hV', hV'sub⟩ := mem_comap.1 hV
  -- placement
  have hconv := (pointConvergesWithin_congr (extend_comp ms z X') W).mp
    (hX'.comp_strictMono hms)
  rw [← hpz] at hconv
  obtain ⟨q, hqev, hq⟩ :=
    (K j).exists_coords_of_pointConvergesWithin p ⟨s, hs⟩ (fun n => X' (ms n)) hconv
  have hq1 : Tendsto (fun n => (q n).1) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hq
  have hq2 : Tendsto (fun n => (q n).2) atTop (𝓝 s) := (continuous_snd.tendsto _).comp hq
  filter_upwards [hqev, (K j).eventually_embedding, hq2.eventually (Metric.ball_mem_nhds s hε₀),
    hq.eventually hV', hq1.eventually (mem_interior_iff_mem_nhds.1 hpQ),
    hq2.eventually (Ioo_mem_nhds hsαβ.1 hsαβ.2)] with n hn' hemb hd hVn hQn hαβn
  intro _
  obtain ⟨hn, hl, hxeq⟩ := hn'
  obtain ⟨hsub', -, -⟩ := hemb
  have ht : ((X' (ms n)).time : ℝ) = (q n).2 := by rw [← hxeq]; rfl
  have hnhds : ((K j).chart n).times ∈ 𝓝 (q n).2 :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hd) (hball.trans hsub')
  have hmem : (K j).lim.toSpaceTime ((q n).1, ⟨(q n).2, hl⟩) ∈ regularParabolicBall
      hS.ordConnected_times hIn hS.regularPartsCompatible' none z ε :=
    hOP (hV'sub (show q n ∈ V' from hVn))
  have hl' : ((X' (ms n)).time : ℝ) ∈ (K j).lim.times := ht ▸ hl
  have hs' : ((X' (ms n)).time : ℝ) ∈ ((K j).chart n).openTimes :=
    ht ▸ ⟨mem_of_mem_nhds hnhds, mem_nhdsWithin_of_mem_nhds hnhds⟩
  have e₁ : (K j).lim.toSpaceTime ((q n).1, ⟨_, hl'⟩) =
      (K j).lim.toSpaceTime ((q n).1, ⟨(q n).2, hl⟩) :=
    congrArg (K j).lim.toSpaceTime (Prod.ext rfl (Subtype.ext ht))
  have e₂ : ((K j).chart n).toSpaceTime ((K j).toCarrier n (q n).1, ⟨(q n).2, hn⟩) =
      ((K j).chart n).toSpaceTime ((K j).toCarrier n (q n).1, ⟨_, hs'.1⟩) :=
    congrArg ((K j).chart n).toSpaceTime (Prod.ext rfl (Subtype.ext ht.symm))
  exact ⟨j, (q n).1, hQn, ht ▸ Ioo_subset_Icc_self hαβn, hs', hl', e₁ ▸ hmem,
    hxeq.symm.trans e₂⟩

/-- **(ii-a) over (NL-1), (T-a), (T-b)**: `regularStarBoxSliceLiftNear_of_children` with (NL-0)
proved. -/
theorem regularStarBoxSliceLiftNear_of_stepChildren
    (hstep : RegularStarBoxSliceLiftStepStatement.{u})
    (hlad : RegularStarBoxTubeLadderStatement.{u})
    (htr : RegularStarBoxLadderTransitionStatement.{u}) :
    RegularStarBoxSliceLiftNearStatement.{u} :=
  regularStarBoxSliceLiftNear_of_children regularStarBoxSliceLiftBase hstep hlad htr

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (NL-1), (ii-b), (T-a), (T-b)**:
`nashRowLimitCurvatureRadiusFloor'_of_sliceLiftNearChildren` with (NL-0) proved. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLiftStepChildren
    (hstep : RegularStarBoxSliceLiftStepStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hlad : RegularStarBoxTubeLadderStatement.{u})
    (htr : RegularStarBoxLadderTransitionStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceLiftNearChildren regularStarBoxSliceLiftBase hstep hB
    hlad htr

end RicciFlow.Bamler.Structure
