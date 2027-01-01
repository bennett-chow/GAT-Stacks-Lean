/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SuperlevelVolumeProof
import RicciFlow.Bamler.Structure.Thm1560RegularKernelApproxProof
import RicciFlow.Bamler.Structure.Thm1545b
import RicciFlow.Bamler.Structure.NashSupportRowPrimeConsumers
import RicciFlow.Bamler.Volume.OriginalNoncollapseInterval

/-! # Noncollapsing of half-radius balls from a row Nash floor, over two named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (h), l.4862–4864;
Bamler I, arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Thm_NLC` (`HKThmNLC`, Theorem 6.1).

* `LimitRow.ofReal_le_sliceVolume_ball_of_slabRadius_nash` (**proved**): Bamler I `HKThmNLC`
  on one row, from `volume_ball_ge_of_curvatureRadius_and_entropy_on_interval`: if
  `r_Rm(x) > n q₀` on the slab, `q₀² ≤ τ`, the slab reaches below `𝔱x - τ` and
  `𝒩_x(τ) ≥ -Y'`, then `|B(x, q₀)| ≥ c_n e^{-Y'} q₀ⁿ`.
* child `Thm1560WindowRadiusFrequentStatement`: along every row family converging to a point
  `z` of negative time with `r̃(z) > θ`, the slab radii are frequently `> θ`.
* child `Thm1560RowBallVolumeLimitStatement`: a frequent row volume floor `|B(xₖ, ρ)| ≥ α`,
  `ρ ≤ θ/4`, at row points `xₖ → q ∈ ℛ_t` with `r_Rm(xₖ) > θ`, gives `|B(q, θ/2)| ≥ α/2`.
* `thm1560NashFloorBallVolume_of_children`: `Thm1560NashFloorBallVolumeStatement` over the two
  children, with `q₀ = min(θ/(4n), √T̄)` and `c = c_n e^{-Y'} q₀ⁿ / 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open RicciFlow.Bamler.Volume
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The row noncollapsing (proved) -/

/-- **Bamler I `HKThmNLC` on one row of a limit-row sequence.** -/
theorem LimitRow.ofReal_le_sliceVolume_ball_of_slabRadius_nash [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (i : ℕ)
    (a : (Z i).slabPair.flow.SpaceTime) {q₀ τ Y' : ℝ} (hq : 0 < q₀) (hscale : q₀ ^ 2 ≤ τ)
    (hs : (Z i).shiftStart < (a.time : ℝ) - τ)
    (hrad : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * q₀) <
      selbrSlabRadius Z R i a.point.val a.time)
    (hN : -Y' ≤ limitPointedNash (Z i).slabPair.flow (Module.finrank ℝ E) a τ) :
    ENNReal.ofReal (noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-Y') *
      q₀ ^ Module.finrank ℝ E) ≤
      sliceVolume (Z i).shiftMetric a.time
        (riemannianBallOf ((Z i).shiftMetric a.time) a.point.val q₀) := by
  let ρ := (limitRowWindowNashSupportRow' Z id R 0 0 i).toNashSupportRow
  have ha0 : (a.time : ℝ) ≤ 0 := a.time.2.2
  have hτ : 0 < τ := (pow_pos hq 2).trans_le hscale
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hN' := hN.trans_eq ((Z i).slab_limitPointedNash_eq_shift a hτ hs)
  have hslab : Icc ((a.time : ℝ) - τ) a.time ⊆ ρ.timeInterval.carrier :=
    have hs2 : (Z (id (i + 0))).shiftStart < (a.time : ℝ) - τ := hs
    fun s hs' => ⟨by linarith [hs'.1], hs'.2.trans ha0⟩
  have h := volume_ball_ge_of_curvatureRadius_and_entropy_on_interval ρ.solution
    ρ.ordConnected (fun _ h => h) ρ.isRicciFlowOn ρ.isKernel hq hscale hslab hn a.point.val
    hrad hN'
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  unfold Measure.real
  exact ENNReal.ofReal_toReal_le

/-! ## The children -/

variable (E) in
/-- **Child: the slab radii along a converging family are frequently above `θ`** (Bamler III,
`Lem_tdrrm` (a), l.4743). For a limit-row slab limit with the selected radius `r̃` of
`Thm1560IsSlabWindowRadius` along `φ ∘ ψ`, every `z` of negative time with `r̃(z) > θ` and every
row family `aₖ → z` within `C`: frequently `r_Rm(aₖ) > θ`.

*Why true.* Pick `w < 𝔱z` and a tail `M` with `shiftStart < w` on the tail and `Setting` on the
window `(w, 0)` (`IsLimitRowSlabLimit.exists_setting_restrict`), with `M` so large that the
`aₖ`, `k ≥ M`, have times in `(w, 0)` (`LimitRowPointConverges.tendsto_time`). Then
`k ↦ a (ψ (k + M'))` is a family of the window of `φ ∘ ψ` converging to `z` (subsequences of a
converging family converge, `ψ` strictly increasing), so by `SelbrWindowConv` its slab radii
tend to `r̃(z) > θ`; hence eventually along `ψ`, so frequently, `r_Rm(aₖ) > θ`. -/
def Thm1560WindowRadiusFrequentStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ (z : R.flow.SpaceTime), (z.time : ℝ) < 0 → ∀ (θ : ℝ), ENNReal.ofReal θ < Rad z →
      ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C z a →
        ∃ᶠ k in atTop, ENNReal.ofReal θ < selbrSlabRadius Z R (φ k) (a k).point.val (a k).time

variable (E) in
/-- **Child: row ball volumes pass to the limit on `ℛ`** (Bamler III, l.4862–4864, with
`Lem_tdrrm` (g) and Bamler II, Theorem 9.31). For `q ∈ ℛ_t`, `t < 0`, row points `aₖ → q`
within `C`, `0 < ρ ≤ θ/4` and `α`: if frequently `r_Rm(aₖ) > θ` and
`|B_{g_{𝔱aₖ}}(aₖ, ρ)| ≥ α`, then `|B(q, θ/2)| ≥ α/2` in `ℛ_t`.

*Why true.* Pass to the subsequence where both hold. On it `|Rm| ≤ θ⁻²` on the two-sided
`P(aₖ; θ)`; every limit of points `yₖ ∈ B(aₖ, 2ρ)` has a radius floor `θ - 2ρ > 0`, hence lies
in `ℛ* = ℛ` (`Cl_rrm_RRstar_conv` (a), `Cor_RRstar_RR`), and such limits form, with `q`, a
compact part of `ℛ_t` inside `B(q, 3ρ) ⊆ B(q, θ/2)` (`Lem_tdrrm` (g)). The smooth convergence on
`ℛ` (Theorem 9.31: maps `ψₖ` from an exhaustion of `ℛ` into the rows, `ψₖ(y) → y` within `C`,
`ψₖ^* gₖ → g` in `C^∞_loc`) therefore eventually maps an open part of `B(q, θ/2)` onto a set
containing `B(aₖ, ρ)` (as `d(ψₖ(q), aₖ) → 0`), with volume distortion `→ 1`; so
`|B(q, θ/2)| ≥ (1 - o(1)) α ≥ α/2`, as in
`ParabolicStage.le_regularBallVolume_uniform_of_eventually_lower`. -/
def Thm1560RowBallVolumeLimitStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (t : ℝ), t < 0 → ∀ (θ : ℝ), 0 < θ →
      ∀ q : R.flow.regularPart, q ∈ (thm1560Spacetime R.flow hI hIn hcompat).slice t →
      ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C q.val a →
      ∀ (ρ α : ℝ), 0 < ρ → ρ ≤ θ / 4 →
        (∃ᶠ k in atTop, ENNReal.ofReal θ < selbrSlabRadius Z R (φ k) (a k).point.val (a k).time ∧
          ENNReal.ofReal α ≤ sliceVolume (Z (φ k)).shiftMetric (a k).time
            (riemannianBallOf ((Z (φ k)).shiftMetric (a k).time) (a k).point.val ρ)) →
        ENNReal.ofReal (α / 2) ≤ (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
          ((thm1560Spacetime R.flow hI hIn hcompat).sliceBall q (θ / 2))

/-! ## The assembly -/

/-- **`Thm1560NashFloorBallVolumeStatement` over the two children.** -/
theorem thm1560NashFloorBallVolume_of_children
    (hrad : Thm1560WindowRadiusFrequentStatement.{u} E)
    (hvol : Thm1560RowBallVolumeLimitStatement.{u} E) :
    Thm1560NashFloorBallVolumeStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad t ht θ hθ Y' Tb hTb
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hnR : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  set q₀ : ℝ := min (θ / (4 * Module.finrank ℝ E)) (Real.sqrt Tb) with hq₀def
  have hq₀ : 0 < q₀ := lt_min (by positivity) (Real.sqrt_pos.2 hTb)
  have hq₀θ4 : (Module.finrank ℝ E : ℝ) * q₀ ≤ θ / 4 := by
    calc (Module.finrank ℝ E : ℝ) * q₀
        ≤ (Module.finrank ℝ E : ℝ) * (θ / (4 * Module.finrank ℝ E)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hnR.le
      _ = θ / 4 := by field_simp
  have hq₀θ : (Module.finrank ℝ E : ℝ) * q₀ ≤ θ := by linarith
  have hq₀4 : q₀ ≤ θ / 4 := (le_mul_of_one_le_left hq₀.le hn1).trans hq₀θ4
  have hsq : q₀ ^ 2 ≤ Tb := by
    calc q₀ ^ 2 ≤ Real.sqrt Tb ^ 2 := pow_le_pow_left₀ hq₀.le (min_le_right _ _) 2
      _ = Tb := Real.sq_sqrt hTb.le
  set κ : ℝ := noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-Y') *
    q₀ ^ Module.finrank ℝ E with hκ
  have hκpos : 0 < κ := by
    have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
    positivity
  refine ⟨ENNReal.ofReal (κ / 2), ENNReal.ofReal_pos.2 (by positivity), ?_⟩
  intro q hq hRq hNash
  have hqt : ((q.val.time : ℝ)) = t := (thm1560Spacetime R.flow hI hIn hcompat).mem_slice.1 hq
  obtain ⟨a, ha, -⟩ := exists_limitRowPointConverges hZ q.val
  have hfreq := hrad Y Z hlim φ R C hZ ψ Rad hRad q.val (hqt ▸ ht) θ hRq a ha
  refine hvol Y Z hlim φ R C hZ hI hIn hcompat t ht θ hθ q hq a ha q₀ κ hq₀ hq₀4 ?_
  have hstart : ∀ᶠ k in atTop, (Z (φ k)).shiftStart < ((a k).time : ℝ) - Tb := by
    have h1 := (LimitRow.shiftStart_tendsto_atBot Z hlim).comp hZ.1.tendsto_atTop
    have h3 : ∀ᶠ k in atTop, t - Tb - 1 < ((a k).time : ℝ) - Tb := by
      have := ha.tendsto_time.eventually
        (lt_mem_nhds (show (q.val.time : ℝ) - 1 < q.val.time by linarith))
      filter_upwards [this] with k hk
      rw [hqt] at hk
      linarith
    filter_upwards [h3, h1.eventually (eventually_lt_atBot (t - Tb - 1))] with k hk hk'
    exact hk'.trans hk
  refine (hfreq.and_eventually ((hNash a ha).and hstart)).mono ?_
  rintro k ⟨hr, hNk, hs⟩
  exact ⟨hr, LimitRow.ofReal_le_sliceVolume_ball_of_slabRadius_nash Z R (φ k) (a k) hq₀ hsq hs
    ((ENNReal.ofReal_le_ofReal hq₀θ).trans_lt hr) (hNk Tb ⟨hTb, le_rfl⟩)⟩

end RicciFlow.Bamler.Structure
