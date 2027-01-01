/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxTubeLadderSplit
import RicciFlow.Bamler.Structure.RegularParabolicBallCompactNbhdProof
import RicciFlow.Bamler.MetricFlow.Separation

/-! # (L-2) closure capture, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4804–4806); journal
Definitions 9.2, 9.6. The child (L-2) `RegularStarBoxClosureCaptureStatement` of
`regularStarBoxTubeLadder_of_children` (`RegularStarBoxTubeLadderSplit.lean`).

Proof. For `ρ ≤ 0` the ball `P(z; ρ)` is empty, so the closure in the hypothesis is empty. For
`0 < ρ < ρ' ≤ s₁ < s'`, `P(z; ρ')` is unscathed (`IsUnscathed.mono`) with window inside `[a, b]`,
so `regularParabolicBallCompactNbhd` gives a compact `L` and an open `O` with
`P(z; ρ) ⊆ L ⊆ O ⊆ P(z; ρ')`. Space-time is R₁ (`naturalR1Space`), so
`cl P(z; ρ) ⊆ cl L ⊆ O` (`IsCompact.closure_subset_of_isOpen`). The chart map `K_j.lim` is
continuous on `Carrier × I'_j`, and `Carrier × I'_j → Carrier × ℝ` is inducing, so a closure point
`(p, τ)` with `τ ∈ I'_j` of the parameter set is mapped into `cl P(z; ρ)`.

Main results:
* `regularParabolicBall_eq_empty_of_nonpos` : `P(x; r) = ∅` for `r ≤ 0`;
* `regularStarBoxClosureCapture` : (L-2) proved.

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal Manifold

universe u
namespace RicciFlow.Bamler.Structure

/-- **Regular parabolic balls of nonpositive radius are empty.** -/
theorem regularParabolicBall_eq_empty_of_nonpos {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P) (o : Option ℕ)
    (x : (P o).flow.SpaceTime) {r : ℝ} (hr : r ≤ 0) :
    regularParabolicBall hI hIn hcompat o x r = ∅ := by
  unfold regularParabolicBall
  split_ifs with hx
  · refine image_eq_empty.2 (eq_empty_iff_forall_notMem.2 fun w hw => ?_)
    obtain ⟨v, hv, -, -, -⟩ := (regularSpacetime hI hIn hcompat o).mem_parabolicNbhd.1 hw
    have h2 := hv.2
    rw [ENNReal.ofReal_eq_zero.2 hr] at h2
    exact ENNReal.not_lt_zero h2
  · rfl

/-- **(L-2) proved**: closure points of the chart parameters over `P(z; ρ)` land in `P(z; ρ')`
for `ρ < ρ' ≤ s₁`. See the module docstring. -/
theorem regularStarBoxClosureCapture : RegularStarBoxClosureCaptureStatement.{u} := by
  intro I P A C W H hS hIn z θ _ ha hb s' _ hs'θ hun _ _ s'' s₁ _ _ hs₁
    ms _ m K Q α β _ _ _ _ ρ ρ' hρρ' hρ's₁ j p τ hl hcl
  set B : Set (P none).flow.SpaceTime :=
    regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ρ with hB
  set g : (K j).lim.Carrier × (K j).lim.times → (P none).flow.SpaceTime :=
    (K j).lim.toSpaceTime with hg
  set e : (K j).lim.Carrier × (K j).lim.times → (K j).lim.Carrier × ℝ :=
    fun q => (q.1, (q.2 : ℝ)) with he
  have hgc : Continuous g := (K j).lim.isOpenEmbedding_toSpaceTime.continuous
  have hei : IsInducing e := IsInducing.id.prodMap IsInducing.subtypeVal
  -- the chart point lies in the closure of `P(z; ρ)`
  have hmemcl : g (p, ⟨τ, hl⟩) ∈ closure B := by
    have hS' : {x : (K j).lim.Carrier × ℝ | ∃ hx : x.2 ∈ (K j).lim.times,
        (K j).lim.toSpaceTime (x.1, ⟨x.2, hx⟩) ∈ B} ⊆ e '' (g ⁻¹' B) := by
      rintro ⟨q, t⟩ ⟨ht, hqt⟩
      exact ⟨(q, ⟨t, ht⟩), hqt, rfl⟩
    have h1 : (p, (⟨τ, hl⟩ : (K j).lim.times)) ∈ closure (g ⁻¹' B) := by
      rw [hei.closure_eq_preimage_closure_image]
      exact closure_mono hS' hcl
    exact hgc.closure_preimage_subset B h1
  -- the closure of `P(z; ρ)` lies in `P(z; ρ')`
  have hclo : closure B ⊆
      regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ρ' := by
    rcases le_or_gt ρ 0 with hρ0 | hρ0
    · rw [hB, regularParabolicBall_eq_empty_of_nonpos _ _ _ none z hρ0, closure_empty]
      exact empty_subset _
    have hρ'0 : 0 < ρ' := hρ0.trans hρρ'
    have hρ's' : ρ' < s' := hρ's₁.trans_lt hs₁
    obtain ⟨hz, hU⟩ := hun
    have hsq : ρ' ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hρ'0.le hρ's'.le 2
    have hsqθ : ρ' ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hρ'0.le (hρ's'.trans hs'θ).le 2
    have hun' : RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z ρ' :=
      ⟨hz, hU.mono hρ's'.le hsq hsq⟩
    obtain ⟨a, haI, ha'⟩ := ha
    obtain ⟨b, hbI, hb'⟩ := hb
    have hwin : Icc ((z.time : ℝ) - ρ' ^ 2) (z.time + ρ' ^ 2) ⊆ (P none).times :=
      (Icc_subset_Icc (by linarith) (by linarith)).trans
        ((hS.ordConnected_times none).out haI hbI)
    obtain ⟨L, O, hL, hO, hBL, hLO, hOP⟩ :=
      regularParabolicBallCompactNbhd P hS.ordConnected_times hIn hS.regularPartsCompatible' none
        z ρ ρ' hρ0 hρρ' hun' hwin
    exact (closure_mono hBL).trans ((hL.closure_subset_of_isOpen hO hLO).trans hOP)
  exact hclo hmemcl

end RicciFlow.Bamler.Structure
