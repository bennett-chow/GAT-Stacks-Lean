/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxRebaseRoomSplit
import RicciFlow.Bamler.Structure.RegularStarBoxLebesgueProof

/-! # (Ra-2) a uniform room of the box cover, proved; B1-iii unconditional

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4804–4806). The
child (Ra-2) `RegularStarBoxRoomLebesgueStatement` of `regularStarBoxRebaseRoom_of_children`
(`RegularStarBoxRebaseRoomSplit.lean`).

As in (L-1) `regularStarBoxLebesgue` (J421): for `ρ < s₁` the compact neighbourhood (K)
(`regularParabolicBallCompactNbhd`, radii `(max ρ 0 + s₁)/2 < s₁`) gives a compact `L` with
`P(z; ρ) ⊆ L ⊆ P(z; s₁)`. Let `S_{j,n}` be the chart parameters `(q, τ)` with `q ∈ int Q_j`,
`τ ∈ (α_j, β_j)` and room `B_{g_τ}(q, 2/(n+1)) ⊆ Q_j`. The sets
`V_n = ⋃_j K_j.lim(int S_{j,n})` are open (open embeddings) and increase with `n`. They cover `L`:
by the box cover hypothesis `y = K_j.lim(p, s)` with `p ∈ int Q_j`; a small ball
`B_{g_s}(p, R) ⊆ Q_j` exists (`exists_riemannianBallOf_subset_of_mem_nhds`), and (Ra-3b)
`regularChartRoomPersistence` gives room `R/2` on a product neighbourhood of `(p, s)`, so
`(p, s) ∈ int S_{j,n}` once `2/(n+1) < R/2`. A finite subcover (`IsCompact.elim_directed_cover`)
gives `L ⊆ V_N` and `r₀ = 1/(N+1)`; the chart time of `x = K_j.lim(q, τ)` is `τ = t(x)`.

Main results:
* `regularStarBoxRoomLebesgue`: (Ra-2) proved;
* `regularStarBoxRebaseRoom`: (R-a) proved;
* `nashRowLimitCurvatureRadiusFloor'_proved`: B1-iii proved, through
  `nashRowLimitCurvatureRadiusFloor'_of_roomLebesgue`.

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal ENNReal Manifold

universe u
namespace RicciFlow.Bamler.Structure

/-- **(Ra-2) proved**: for `ρ < s₁` one room `2 r₀ > 0` of the box cover over `P(z; ρ)`. -/
theorem regularStarBoxRoomLebesgue : RegularStarBoxRoomLebesgueStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ⟨a, ha, hat⟩ ⟨b, hb, hbt⟩ s' hs' hs'θ hun _hcurv _hsm s'' s₁
    hs'' hs''s₁ hs₁s' ms _hms m K Q α β hQ hαβ _hbox hcov ρ hρ
  -- the compact tube `P(z; ρ) ⊆ L ⊆ P(z; s₁)`, as in (L-1)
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
  -- the chart parameters with room `2/(n+1)`
  let S : ∀ j, ℕ → Set ((K j).lim.Carrier × (K j).lim.times) := fun j n =>
    {x | x.1 ∈ interior (Q j) ∧ (x.2 : ℝ) ∈ Ioo (α j) (β j) ∧
      ∀ q'' : (K j).lim.Carrier, riemannianEDistOf (I := 𝓡 (K j).lim.dim)
        ((K j).lim.metric x.2) x.1 q'' < ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1))) → q'' ∈ Q j}
  have hSmono : ∀ j, Monotone (S j) := by
    rintro j n n' hnn' x ⟨hx1, hx2, hx3⟩
    refine ⟨hx1, hx2, fun q'' hq'' => hx3 q'' (hq''.trans_le ?_)⟩
    have hle : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnn' 1)
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the increasing open cover
  let V : ℕ → Set (P none).flow.SpaceTime := fun n =>
    ⋃ j, (K j).lim.toSpaceTime '' interior (S j n)
  have hVo : ∀ n, IsOpen (V n) := fun n => isOpen_iUnion fun j =>
    (K j).lim.isOpenEmbedding_toSpaceTime.isOpenMap _ isOpen_interior
  have hVmono : Monotone V := by
    intro n n' hnn' x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨j, image_mono (interior_mono (hSmono j hnn')) hj⟩
  have hLV : L ⊆ ⋃ n, V n := by
    intro y hy
    obtain ⟨j, p, hp, s, hs, hsK, rfl⟩ := hcov y (hOP (hLO hy))
    have hsI : (K j).lim.times ∈ 𝓝 s :=
      mem_of_superset (Ioo_mem_nhds hs.1 hs.2) fun t ht =>
        (K j).lim.openTimes_subset (hαβ j (Ioo_subset_Icc_self ht))
    -- a positive room at `(p, s)`, persisting near `(p, s)`
    obtain ⟨R, hR, hball⟩ := exists_riemannianBallOf_subset_of_mem_nhds ((K j).lim.metric s) p
      (mem_interior_iff_mem_nhds.1 hp)
    obtain ⟨U, hU, η, hη, hpers⟩ := regularChartRoomPersistence _ (K j).lim (Q j) (hQ j) p s hsI
      R (R / 2) (by linarith) (fun q'' h => hball h)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < R / 4 by linarith)
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨j, (p, ⟨s, hsK⟩), ?_, rfl⟩⟩
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset (prod_mem_nhds
      (inter_mem hU (isOpen_interior.mem_nhds hp))
      (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (inter_mem (Ioo_mem_nhds hs.1 hs.2) (Ioo_mem_nhds (by linarith : s - η < s)
          (by linarith : s < s + η))))) ?_)
    rintro ⟨q', τ'⟩ ⟨⟨hq'U, hq'Q⟩, hτ'1, hτ'2⟩
    refine ⟨hq'Q, hτ'1, fun q'' hq'' => hpers q' hq'U τ' τ'.2 ?_ q'' (hq''.trans_le ?_)⟩
    · exact abs_sub_lt_iff.2 ⟨by linarith [hτ'2.2], by linarith [hτ'2.1]⟩
    · exact ENNReal.ofReal_le_ofReal (by linarith)
  -- a finite subcover
  obtain ⟨N, hN⟩ := hL.elim_directed_cover V hVo hLV hVmono.directed_le
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hN (hρL hx))
  obtain ⟨⟨q, ⟨t, ht⟩⟩, hqt, hxq⟩ := hj
  have htime : (x.time : ℝ) = t := by
    rw [← hxq]
    rfl
  subst htime
  obtain ⟨hq, hti, hroom⟩ := interior_subset hqt
  exact ⟨j, q, hq, ht, hti, hxq, hroom⟩

/-- **(R-a) proved**: `regularStarBoxRebaseRoom_of_roomLebesgue` with (Ra-2) proved. -/
theorem regularStarBoxRebaseRoom : RegularStarBoxRebaseRoomStatement.{u} :=
  regularStarBoxRebaseRoom_of_roomLebesgue regularStarBoxRoomLebesgue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii proved**: `nashRowLimitCurvatureRadiusFloor'_of_roomLebesgue` (J452) with (Ra-2)
proved. -/
theorem nashRowLimitCurvatureRadiusFloor'_proved :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_roomLebesgue regularStarBoxRoomLebesgue

end RicciFlow.Bamler.Structure
