/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxTubeLadderSplit
import RicciFlow.Bamler.Structure.RegularParabolicBallCompactNbhdProof

/-! # (L-1) A uniform time margin of the box cover, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4804–4806). The
child (L-1) `RegularStarBoxLebesgueStatement` of `regularStarBoxTubeLadder_of_children`
(`RegularStarBoxTubeLadderSplit.lean`).

For `ρ < s₁` put `r₁ = (max ρ 0 + s₁)/2`, so `max ρ 0 < r₁ < s₁`. The compact neighbourhood (K)
(`regularParabolicBallCompactNbhd`, at radii `r₁ < s₁`; `P(z; s₁)` is unscathed as `s₁ < s'`
and its window lies in `[a, b] ⊆ I^∞`) is a compact `L` with `P(z; ρ) ⊆ P(z; r₁) ⊆ L ⊆ P(z; s₁)`.
The sets `V_n = ⋃_j K_j.lim(int Q_j × ((α_j + 1/(n+1), β_j - 1/(n+1)) ∩ I'_j))` are open (each
`K_j.lim` is an open embedding), increase with `n`, and cover `P(z; s₁)` by the box cover
hypothesis, so `L ⊆ V_N` for one `N` (`IsCompact.elim_directed_cover`), and `η = 1/(N+1)`
works: the chart time of `x = K_j.lim(q, τ)` is `τ = t(x)`.

Main results:
* `regularParabolicBall_eq_empty_of_neg`: `P(x; r) = ∅` for `r < 0`;
* `regularStarBoxLebesgue`: (L-1) proved.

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

/-- **A regular parabolic ball of negative radius is empty.** -/
theorem regularParabolicBall_eq_empty_of_neg {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P) (o : Option ℕ)
    (x : (P o).flow.SpaceTime) {r : ℝ} (hr : r < 0) :
    regularParabolicBall hI hIn hcompat o x r = ∅ := by
  unfold regularParabolicBall
  split_ifs with hx
  · refine image_eq_empty.2 (eq_empty_of_forall_notMem fun w hw => ?_)
    obtain ⟨v, hv, -⟩ := (regularSpacetime hI hIn hcompat o).mem_parabolicNbhd.1 hw
    have h := hv.2
    rw [ENNReal.ofReal_of_nonpos hr.le] at h
    exact ENNReal.not_lt_zero h
  · rfl

/-- **(L-1) proved**: for `ρ < s₁` one time margin `η > 0` of the box cover over `P(z; ρ)`. -/
theorem regularStarBoxLebesgue : RegularStarBoxLebesgueStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ⟨a, ha, hat⟩ ⟨b, hb, hbt⟩ s' hs' hs'θ hun _hcurv _hsm s'' s₁
    hs'' hs''s₁ hs₁s' ms _hms m K Q α β _hQ _hαβ _hbox hcov ρ hρ
  have hs₁ : 0 < s₁ := hs''.trans hs''s₁
  have hsq : s₁ ^ 2 < θ ^ 2 := pow_lt_pow_left₀ (hs₁s'.trans hs'θ) hs₁.le two_ne_zero
  have hwin : Icc ((z.time : ℝ) - s₁ ^ 2) (z.time + s₁ ^ 2) ⊆ (P none).times :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans ((hS.ordConnected_times none).out ha hb)
  have hun₁ : RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z s₁ := by
    obtain ⟨hz, hu⟩ := hun
    have h2 : s₁ ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs₁.le hs₁s'.le 2
    exact ⟨hz, hu.mono hs₁s'.le h2 h2⟩
  have hmax : max ρ 0 < s₁ := max_lt hρ hs₁
  have hr₁0 : 0 < (max ρ 0 + s₁) / 2 := by
    have := le_max_right ρ 0
    linarith
  have hr₁s₁ : (max ρ 0 + s₁) / 2 < s₁ := by linarith
  obtain ⟨L, O, hL, -, hPL, hLO, hOP⟩ :=
    regularParabolicBallCompactNbhd P hS.ordConnected_times hIn hS.regularPartsCompatible' none z
      ((max ρ 0 + s₁) / 2) s₁ hr₁0 hr₁s₁ hun₁ hwin
  have hρL :
      regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ρ ⊆ L := by
    rcases lt_or_ge ρ 0 with hρ0 | hρ0
    · exact (regularParabolicBall_eq_empty_of_neg _ _ _ none z hρ0).subset.trans (empty_subset _)
    · refine (regularParabolicBall_mono_of_nonneg _ _ _ none z hρ0 ?_).trans hPL
      have := le_max_left ρ 0
      linarith
  -- the increasing open cover by the boxes with margin `1/(n+1)`
  let V : ℕ → Set (P none).flow.SpaceTime := fun n => ⋃ j, (K j).lim.toSpaceTime ''
    (interior (Q j) ×ˢ
      {τ : (K j).lim.times | (τ : ℝ) ∈ Ioo (α j + 1 / ((n : ℝ) + 1)) (β j - 1 / ((n : ℝ) + 1))})
  have hVo : ∀ n, IsOpen (V n) := fun n => isOpen_iUnion fun j =>
    (K j).lim.isOpenEmbedding_toSpaceTime.isOpenMap _
      (isOpen_interior.prod (isOpen_Ioo.preimage continuous_subtype_val))
  have hVmono : Monotone V := by
    intro n n' hnn' x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨p, ⟨hp, hτ⟩, rfl⟩ := hj
    refine mem_iUnion.2 ⟨j, p, ⟨hp, ?_⟩, rfl⟩
    have hle : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnn' 1)
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hLV : L ⊆ ⋃ n, V n := by
    intro y hy
    obtain ⟨j, p, hp, s, hs, hsK, rfl⟩ := hcov y (hOP (hLO hy))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hs.1) (sub_pos.2 hs.2))
    have h1 := hn.trans_le (min_le_left _ _)
    have h2 := hn.trans_le (min_le_right _ _)
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨j, (p, ⟨s, hsK⟩), ⟨hp, ?_⟩, rfl⟩⟩
    exact ⟨by linarith, by linarith⟩
  obtain ⟨N, hN⟩ := hL.elim_directed_cover V hVo hLV hVmono.directed_le
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun x hx _ => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hN (hρL hx))
  obtain ⟨⟨q, τ⟩, ⟨hq, hτ⟩, rfl⟩ := hj
  refine ⟨j, q, hq, τ.2, rfl, fun t' ht' _ => ?_⟩
  rw [RegularChart.toSpaceTime_time, abs_le] at ht'
  have hτ' : α j + 1 / ((N : ℝ) + 1) < τ ∧ (τ : ℝ) < β j - 1 / ((N : ℝ) + 1) := hτ
  exact ⟨by linarith [hτ'.1, ht'.1], by linarith [hτ'.2, ht'.2]⟩

end RicciFlow.Bamler.Structure
