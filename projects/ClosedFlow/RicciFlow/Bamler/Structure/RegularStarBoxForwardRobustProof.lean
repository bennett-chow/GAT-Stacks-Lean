/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxTubeLadderSplit
import RicciFlow.Bamler.Structure.RegularStarBoxLadderTransitionProof
import RicciFlow.Bamler.Structure.RegularParabolicBallCompactNbhdProof

/-! # (Lad-3) forward robustness of a box chart line, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4804–4806); journal
Definitions 9.3, 9.6. The child (Lad-3) `RegularStarBoxForwardRobustStatement`
(`RegularStarBoxTubeLadderSplit.lean`, J412's (L-3)).

With `x = K_j.lim(q, τ) ∈ P(z; ρ)`: `x = v(τ)` for some `v ∈ B(z, ρ)` (so `ρ > 0`). The window
`J = [τ - c, τ + c] ∩ [t(z) - T, t(z) + T]` is compact and lies in `[α_j, β_j]`, inside the
relatively interior chart times. For `t' ∈ J` the chart line gives `x(t') = K_j.lim(q, t')`
(`regularChart_exists_survivesTo_regularPart`), so `K_j.lim(q, t') = v(t')` (`SurvivesTo.trans`)
lies in the open set `O` of worldline points `y(r)`, `y ∈ B(z, ρ')`,
`r ∈ (t(z) - ρ'², t(z) + ρ'²)` (`isOpen_flowedSliceBall_Ioo`; `|t' - t(z)| ≤ T ≤ ρ² < ρ'²`),
and `O ⊆ P(z; ρ')`. The preimage of `O` under the limit chart is open in `Carrier × I'_j`,
hence the trace of an open `G ⊆ Carrier × ℝ` containing `{q} × J`; the tube lemma
(`IsCompact.eventually_forall_of_forall_eventually`) gives the neighbourhood `U` of `q`.

Main results:
* `regularStarBoxForwardRobust` : (Lad-3) proved;
* `regularStarBoxTubeLadder_of_lebesgue_closureCapture` : (T-a) ⇐ (Lad-1) + (Lad-2);
* `regularStarBoxChainTransition_of_lebesgue_closureCapture` :
  (C-trans) ⇐ (Lad-1) + (Lad-2) (with (T-b) `regularStarBoxLadderTransition`, J409).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal Manifold

universe u
namespace RicciFlow.Bamler.Structure

/-- **(Lad-3) proved.** A box chart line through `K_j.lim(q, τ) ∈ P(z; ρ)` (`T ≤ ρ²`) stays in
`P(z; ρ')` over its window times, for parameters near `q`: the line over the compact window lies
in the open set of worldline points of `B(z, ρ')` over `(t(z) - ρ'², t(z) + ρ'²)`, and the tube
lemma spreads this to a neighbourhood of `q`. -/
theorem regularStarBoxForwardRobust : RegularStarBoxForwardRobustStatement.{u} := by
  intro I P A C W H hS hIn z θ _ _ _ s' _ _ hun _ _ s'' s₁ _ _ _ ms _ m K Q α β _ hαβ _ _
    ρ ρ' hTρ hρρ' _ j q _ τ hl hτz hxρ c hc
  obtain ⟨hz, -⟩ := hun
  set R := regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' none
  set T : ℝ := (s₁ ^ 2 + s'' ^ 2) / 2
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact ⟨univ, univ_mem, fun _ _ t' ht' _ =>
      absurd ht' (not_le.2 (lt_of_lt_of_le hc0 (abs_nonneg _)))⟩
  -- the base point `x = v(τ)`, `v ∈ B(z, ρ)`
  have hxρ' := hxρ
  rw [regularParabolicBall, dite_eq_left hz] at hxρ'
  obtain ⟨w, hw, hweq⟩ := hxρ'
  obtain ⟨v, hv, t₀, -, hvw⟩ := R.mem_parabolicNbhd.1 hw
  have hρ0 : 0 < ρ := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hv.2)
  have hsq : ρ ^ 2 < ρ' ^ 2 := by nlinarith
  -- the open set of worldline points of `B(z, ρ')`
  set O : Set (P none).flow.regularPart := {w | ∃ y ∈ R.sliceBall ⟨z, hz⟩ ρ',
    ∃ r ∈ Ioo (R.time ⟨z, hz⟩ - ρ' ^ 2) (R.time ⟨z, hz⟩ + ρ' ^ 2), R.SurvivesTo y r w}
  have hO : IsOpen O := R.isOpen_flowedSliceBall_Ioo _ _ _ _
  have hSo : IsOpen (Subtype.val '' O : Set (P none).flow.SpaceTime) :=
    (P none).flow.isOpen_regularPart.isOpenMap_subtype_val _ hO
  have hOP : Subtype.val '' O ⊆ regularParabolicBall hS.ordConnected_times hIn
      hS.regularPartsCompatible' none z ρ' := by
    rw [regularParabolicBall, dite_eq_left hz]
    refine image_mono ?_
    rintro w ⟨y, hy, r, hr, hyr⟩
    exact R.mem_parabolicNbhd.2 ⟨y, hy, r, Ioo_subset_Icc_self hr, hyr⟩
  -- the compact window
  set Jw : Set ℝ := Icc (τ - c) (τ + c) ∩ Icc ((z.time : ℝ) - T) (z.time + T)
  have hJc : IsCompact Jw := isCompact_Icc.inter_right isClosed_Icc
  have hmemJ : ∀ t' : ℝ, |t' - τ| ≤ c → |t' - z.time| ≤ T → t' ∈ Jw := fun t' h1 h2 => by
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hJopen : ∀ t' ∈ Jw, t' ∈ (K j).lim.openTimes := fun t' ht' => by
    refine hαβ j (hc t' ?_ ?_)
    · rw [abs_le]; exact ⟨by linarith [ht'.1.1], by linarith [ht'.1.2]⟩
    · rw [abs_le]; exact ⟨by linarith [ht'.2.1], by linarith [ht'.2.2]⟩
  have hτJ : τ ∈ Jw := hmemJ τ (by rw [sub_self, abs_zero]; exact hc0) hτz
  have hRt : R.time ⟨z, hz⟩ = (z.time : ℝ) := rfl
  -- the chart line over the window lies in `O`
  have hline : ∀ t' (ht' : t' ∈ Jw),
      (K j).lim.toSpaceTime (q, ⟨t', (hJopen t' ht').1⟩) ∈ Subtype.val '' O := by
    intro t' ht'
    obtain ⟨w', hww', hw'eq⟩ := regularChart_exists_survivesTo_regularPart
      (hI := hS.ordConnected_times none) (hIn := hIn none)
      (hcompat := hS.regularPartsCompatible' none) (K j).lim q (hJopen τ hτJ) (hJopen t' ht')
      w hweq
    refine ⟨w', ⟨v, ⟨hv.1, lt_of_lt_of_le hv.2 (ENNReal.ofReal_le_ofReal hρρ'.le)⟩, t', ?_,
      hvw.trans hww'⟩, hw'eq⟩
    rw [hRt]
    exact ⟨by linarith [ht'.2.1], by linarith [ht'.2.2]⟩
  -- the preimage of `O` in `Carrier × ℝ`
  have hind : Topology.IsInducing
      (fun c : (K j).lim.Carrier × (K j).lim.times => (c.1, (c.2 : ℝ))) :=
    Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  obtain ⟨G, hG, hGeq⟩ := hind.isOpen_iff.1
    (hSo.preimage (K j).lim.isOpenEmbedding_toSpaceTime.continuous)
  have hGmem : ∀ (x : (K j).lim.Carrier) (t' : ℝ) (h : t' ∈ (K j).lim.times),
      (x, t') ∈ G → (K j).lim.toSpaceTime (x, ⟨t', h⟩) ∈ Subtype.val '' O := by
    intro x t' h hx
    have h' : ((x, ⟨t', h⟩) : (K j).lim.Carrier × (K j).lim.times) ∈
        (fun c : (K j).lim.Carrier × (K j).lim.times => (c.1, (c.2 : ℝ))) ⁻¹' G := hx
    rw [hGeq] at h'
    exact h'
  have hqG : ∀ t' ∈ Jw, (q, t') ∈ G := by
    intro t' ht'
    have h' : ((q, ⟨t', (hJopen t' ht').1⟩) : (K j).lim.Carrier × (K j).lim.times) ∈
        (fun c : (K j).lim.Carrier × (K j).lim.times => (c.1, (c.2 : ℝ))) ⁻¹' G := by
      rw [hGeq]
      exact hline t' ht'
    exact h'
  -- the tube lemma
  have hev : ∀ᶠ x in 𝓝 q, ∀ t' ∈ Jw, (x, t') ∈ G :=
    hJc.eventually_forall_of_forall_eventually fun t' ht' => hG.mem_nhds (hqG t' ht')
  refine ⟨_, hev, fun q' hq' t' ht'τ ht'z => ?_⟩
  have ht'J := hmemJ t' ht'τ ht'z
  have hlt := (hJopen t' ht'J).1
  exact ⟨hlt, hOP (hGmem q' t' hlt (hq' t' ht'J))⟩

/-- **(T-a) ⇐ (Lad-1) + (Lad-2)**: `regularStarBoxTubeLadder_of_children` with (Lad-3) proved. -/
theorem regularStarBoxTubeLadder_of_lebesgue_closureCapture
    (hL1 : RegularStarBoxLebesgueStatement.{u})
    (hL2 : RegularStarBoxClosureCaptureStatement.{u}) :
    RegularStarBoxTubeLadderStatement.{u} :=
  regularStarBoxTubeLadder_of_children hL1 hL2 regularStarBoxForwardRobust

/-- **(C-trans) ⇐ (Lad-1) + (Lad-2)**: `regularStarBoxChainTransition_of_tubeChildren` with
(Lad-3) and (T-b) (`regularStarBoxLadderTransition`) proved. -/
theorem regularStarBoxChainTransition_of_lebesgue_closureCapture
    (hL1 : RegularStarBoxLebesgueStatement.{u})
    (hL2 : RegularStarBoxClosureCaptureStatement.{u}) :
    RegularStarBoxChainTransitionStatement.{u} :=
  regularStarBoxChainTransition_of_tubeChildren hL1 hL2 regularStarBoxForwardRobust
    regularStarBoxLadderTransition

end RicciFlow.Bamler.Structure
