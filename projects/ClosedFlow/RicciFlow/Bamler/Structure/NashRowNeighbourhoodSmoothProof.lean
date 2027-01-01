/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowRadiusExtensionSplit
import RicciFlow.Bamler.Structure.NashFloorRow
import RicciFlow.Bamler.Structure.Thm1528WindowNeighbourhoodProof
import RicciFlow.Bamler.MetricFlow.ParabolicLimitTheorem924
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses

/-! # The neighbourhood child of `NashSubseqRadiusStatement'`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4848–4859, citing
Bamler II `SYNConvParabNbhd` (journal Theorem 9.24, `thm924`), in the general setting
`Setting P C W H_n` with restriction-branch rows `NashSupportRow'` of bounded pole times.
`NashRowNeighbourhoodSmoothStatement'` is proved: the port of Lane C's
`noncollapsedRFLimitTdrrmNeighbourhoodSmooth` (`NoncollapsedRFLimitTdrrmNeighbourhoodSmooth.lean`).

* `nashSupportRowNashFloor_of_base`: the uniform Nash floor of `nashSupportRowUniformNashFloor`
  with the base limit time `s₁ < t(x_∞)` given, so the admissible scales `r² ≤ min(τ₀, (t - s₁)/6)`
  are explicit (the same proof).
* `nashRow_eventually_rows_thm924`: the row hypotheses `hP` of `thm924` at a scale `r/2` fixed in
  advance (the Nash-row form of `NoncollapsedRFLimit.eventually_rows_thm924`): the explicit
  floor, the row charts `NashSupportRow'.exists_rowRegularChart` and `regularClauses_of_bounds`.
* `nashRow_neighbourhood_core`: the neighbourhood claim along the given sequence, real threshold.
* `nashRowNeighbourhoodSmooth'`: `NashRowNeighbourhoodSmoothStatement' E`.

The rows' least times cause no problem: the backward neighbourhoods use only the window
`[s₁, s₂]` of limit times around `t(x)`, which lies among the row times eventually
(`Setting.converges`).

Not used: `NashRowStarCoverStatement'`, `NashTransferCoreStatement'` and its consumers,
`NashRowOriginalRadius*`, assertion (g) of `Lem_tdrrm`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlow.Correspondence
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Geometry
open scoped Topology ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **The uniform Nash floor with a given base time** (`nashSupportRowUniformNashFloor`, same
proof). For a limit time `s₁ < t(x_∞)`, one `B` bounds `𝒩_{x_k}(r²)` below for every
`r² ≤ min(τ₀, (t(x_∞) - s₁)/6)`. -/
theorem nashSupportRowNashFloor_of_base {I : Option ℕ → Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀)
    (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k))) (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T)
    (X : ∀ o, (P o).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    {s₁ : ℝ} (hs₁ : s₁ ∈ I none) (hs₁t : s₁ < ((X none).time : ℝ)) :
    ∃ B : ℝ, ∀ r : ℝ, 0 < r → r ^ 2 ≤ min τ₀ ((((X none).time : ℝ) - s₁) / 6) →
      ∀ᶠ k in atTop, -B ≤ pointedNashEntropy (ρ k).metric (ρ k).kernel
        (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ((ρ k).point (X (some k))) := by
  obtain ⟨T, hT⟩ := hTop
  have htI : ((X none).time : ℝ) ∈ I none := (P none).subset (X none).time.2
  set t : ℝ := ((X none).time : ℝ) with ht
  set a : ℝ := s₁ + (t - s₁) / 3 with ha
  set b : ℝ := s₁ + 2 * (t - s₁) / 3 with hb
  have hs₁a : s₁ < a := by linarith
  have hab : a < b := by linarith
  have hbt : b < t := by linarith
  have hIcc : Icc s₁ b ⊆ I none := fun r hr =>
    (hS.ordConnected none).out hs₁ htI ⟨hr.1, hr.2.trans hbt.le⟩
  have hrows : ∀ᶠ k in atTop, Icc s₁ b ⊆ I (some k) :=
    (hS.converges s₁ b hIcc).2.1.mono fun _ hk => hk.1
  have hwin : Icc a b ⊆ (P none).times := fun r hr =>
    hS.fullyDefined none (hIcc ⟨hs₁a.le.trans hr.1, hr.2⟩)
  have hC : ∀ a' b' : ℝ, Icc a' b' ⊆ (P none).times → volume (Icc a' b' \ A) = 0 :=
    fun a' b' h => (hS.converges a' b' (h.trans (P none).subset)).1
  have hfin : ∀ᶠ k in atTop, ∀ (s : (P (some k)).times) (hs : s ≤ (X (some k)).time),
      wassersteinOnePrimal ((P (some k)).conjugate.probability s)
        ((P (some k)).flow.kernelProbability s (X (some k)).time hs (X (some k)).point) ≠ ∞ :=
    Eventually.of_forall fun k s hs => by
      rw [(ρ k).wassersteinOnePrimal_conjugate_kernel_eq (X (some k)) s hs]
      exact kernelProbability_wassersteinOnePrimal_ne_top _
        (isHConcentrated_metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
          (ρ k).isKernel) _ _ _ _ _ _ _
  obtain ⟨A₀, hA⟩ := exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt (C := C) hC
    (fun o => (P o).conjugate) hS.converges.conjugateFlowConvergesWithinOnCompacts X hconv
    hab hwin hbt hfin
  let δ : ℝ≥0 := ⟨min τ₀ ((a - s₁) / 2), le_min hτ₀.le (by linarith)⟩
  have hδ : (0 : ℝ) < δ := lt_min hτ₀ (by linarith)
  have hδτ : (δ : ℝ) ≤ τ₀ := min_le_left _ _
  have hδs : (δ : ℝ) ≤ (a - s₁) / 2 := min_le_right _ _
  have hδeq : (δ : ℝ) = min τ₀ ((t - s₁) / 6) := by
    change min τ₀ ((a - s₁) / 2) = _
    congr 1
    rw [ha]
    ring
  let Tmax : ℝ≥0 := (T - a).toNNReal
  refine ⟨waitingTransportNashBudget (Module.finrank ℝ E) Y₀
    (A₀ / NNReal.sqrt δ) (Tmax / δ), fun r hr hr6 => ?_⟩
  have hrδ : r ^ 2 ≤ (δ : ℝ) := hδeq ▸ hr6
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 t) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  filter_upwards [hA, hrows, htime.eventually (eventually_gt_nhds hbt)] with k hkA hkI hkt
  have htkD : ((X (some k)).time : ℝ) ∈ (ρ k).D :=
    (ρ k).ambient_subset ((P (some k)).subset (X (some k)).time.2)
  have htop : ((X (some k)).time : ℝ) ≤ (ρ k).top := (ρ k).isGreatest.2 htkD
  have hatop : a ≤ (ρ k).top := by linarith
  let Tm : ℝ≥0 := ((ρ k).top - a).toNNReal
  have hTm : (ρ k).top - (Tm : ℝ) = a := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hatop)]
    ring
  have haP : (ρ k).top - (Tm : ℝ) ∈ (P (some k)).times := by
    rw [hTm]
    exact hS.fullyDefined (some k) (hkI ⟨hs₁a.le, hab.le⟩)
  have hle : (⟨_, haP⟩ : (P (some k)).times) ≤ (X (some k)).time :=
    show (ρ k).top - (Tm : ℝ) ≤ (X (some k)).time by rw [hTm]; linarith
  have hW := hkA ⟨_, haP⟩ hTm.le hle
  rw [(ρ k).wassersteinOnePrimal_conjugate_kernel_eq (X (some k)) ⟨_, haP⟩ hle] at hW
  have hs₁D : s₁ ∈ (ρ k).D := (ρ k).ambient_subset (hkI ⟨le_rfl, (hs₁a.trans hab).le⟩)
  have ha'D : min s₁ ((ρ k).top - τ₀) ∈ (ρ k).D := by
    rcases min_choice s₁ ((ρ k).top - τ₀) with h | h <;> rw [h]
    · exact hs₁D
    · exact (ρ k).noncollapsed_mem
  have hslab : Icc (min s₁ ((ρ k).top - τ₀)) (ρ k).top ⊆ (ρ k).D := fun r hr =>
    (ρ k).ordConnected.out ha'D (ρ k).isGreatest.1 hr
  have hwait : min s₁ ((ρ k).top - τ₀) ≤ (ρ k).top - Tm - 2 * (δ : ℝ) := by
    rw [hTm]
    linarith [min_le_left s₁ ((ρ k).top - τ₀)]
  have hmem : (⟨⟨_, htkD⟩, (ρ k).point (X (some k))⟩ :
      (metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
        (ρ k).isKernel).SpaceTime) ∈
      (metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
        (ρ k).isKernel).parabolicNeighborhood ⟨⟨(ρ k).top, (ρ k).isGreatest.1⟩, (ρ k).pole⟩
        A₀ Tm 0 (hslab ⟨by linarith only [hwait, δ.coe_nonneg], sub_le_self _ Tm.coe_nonneg⟩) :=
    ⟨show (ρ k).top - (Tm : ℝ) ≤ (X (some k)).time from hle, by simpa using htop, hW⟩
  have hN := pointedNashEntropy_ge_of_original_parabolicNeighborhood
    (ρ k).toNashSupportRow.solution (ρ k).ordConnected subset_rfl (ρ k).isRicciFlowOn
    (ρ k).isKernel ⟨(ρ k).top, (ρ k).isGreatest.1⟩ ⟨_, htkD⟩ A₀ Tm δ
    (by exact_mod_cast hδ) hslab hwait hδτ (min_le_right _ _) hr hrδ (ρ k).pole
    ((ρ k).point (X (some k))) hmem (ρ k).noncollapsed
  have hmono : Tm / δ ≤ Tmax / δ := by
    gcongr
    exact Real.toNNReal_le_toNNReal (by linarith [hT k])
  exact (neg_le_neg (waitingTransportNashBudget_mono _ _ _ hmono)).trans hN

/-- **The row hypotheses of Theorem 9.24 at a scale fixed in advance** (the Nash-row form of
`NoncollapsedRFLimit.eventually_rows_thm924`). Let row points converge within `C`, with row
radius `> e ≥ n r` eventually, `r² ≤ min(τ₀, (t(x_∞) - s₁)/6)` and
`[t(x_∞) - r², t(x_∞) + r²] ⊂ (s₁, s₂)` for limit times `s₁, s₂`. The explicit Nash floor and the
row charts give, for large `k`, `P°(x_k; r/2, -(r/2)², (r/2)²)` unscathed in the regular part
with `|Rm| ≤ (r/2)⁻²` and `|B(x_k, r/2)| ≥ α > 0`. -/
theorem nashRow_eventually_rows_thm924 {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T) (X : ∀ o, (P o).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    {s₁ s₂ r e : ℝ} (hs₁ : s₁ ∈ I none) (hs₂ : s₂ ∈ I none) (hr : 0 < r)
    (hnr : (Module.finrank ℝ E : ℝ) * r ≤ e)
    (hr6 : r ^ 2 ≤ min τ₀ ((((X none).time : ℝ) - s₁) / 6))
    (hlo : s₁ < ((X none).time : ℝ) - r ^ 2) (hhi : ((X none).time : ℝ) + r ^ 2 < s₂)
    (hrad : ∀ᶠ k in atTop, ENNReal.ofReal e < (ρ k).radius (X (some k))) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ k in atTop, ∃ h : X (some k) ∈ (P (some k)).flow.regularPart,
      (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        ).IsOpenUnscathed ⟨X (some k), h⟩ (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) ∧
      (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        ).RmBoundedOn ((regularSpacetime hS.ordConnected_times hIn
          hS.regularPartsCompatible' (some k)).openParabolicNbhd ⟨X (some k), h⟩ (r / 2)
            ((r / 2) ^ 2) ((r / 2) ^ 2)) ((r / 2) ^ 2)⁻¹ ∧
      ENNReal.ofReal α ≤ regularBallVolume hS.ordConnected_times hIn
        hS.regularPartsCompatible' (some k) (X (some k)) (r / 2) := by
  have hs₁t : s₁ < ((X none).time : ℝ) := by linarith [sq_nonneg r]
  obtain ⟨B, hB⟩ := nashSupportRowNashFloor_of_base P C W hS hτ₀ ρ hTop X hconv hs₁ hs₁t
  have hIcc : Icc s₁ s₂ ⊆ I none := (hS.ordConnected none).out hs₁ hs₂
  have hrows : ∀ᶠ k in atTop, Icc s₁ s₂ ⊆ I (some k) :=
    (hS.converges s₁ s₂ hIcc).2.1.mono fun _ hk => hk.1
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  refine ⟨noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-B) *
    (r / 2) ^ Module.finrank ℝ E, by
      have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
      positivity, ?_⟩
  filter_upwards [hrad, hrows, hB r hr hr6,
    htime.eventually (eventually_gt_nhds (by linarith : s₁ + r ^ 2 < ((X none).time : ℝ))),
    htime.eventually (eventually_lt_nhds (by linarith : ((X none).time : ℝ) < s₂ - r ^ 2))]
    with k hk hkI hkN hk₁ hk₂
  have hcurv : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * r) < (ρ k).radius (X (some k)) :=
    (ENNReal.ofReal_le_ofReal hnr).trans_lt hk
  obtain ⟨ψ, y, ht, he, hb, hw⟩ := (ρ k).exists_rowRegularChart (X (some k)) r B s₁ s₂ hr
    (by linarith [sq_nonneg r]) (hkI.trans (hS.fullyDefined (some k))) hcurv
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) hkN
  have hcl := regularClauses_of_bounds hS.ordConnected_times hIn hS.regularPartsCompatible' ψ y
    ht hr hb hw
  rw [he] at hcl
  unfold RegularUnscathed RegularCurvatureBound at hcl
  obtain ⟨hreg, ⟨_h₁, hU⟩, ⟨_h₂, hRm⟩, hvol⟩ := hcl
  exact ⟨hreg, hU.isOpenUnscathed, fun φ hφ p hp =>
    hRm φ hφ p (RicciFlowSpacetime.openParabolicNbhd_subset_parabolicNbhd _ _ _ _ _ hp), hvol⟩

/-- **The neighbourhood claim along the given sequence, real threshold** (l.4848–4859, Bamler II
Theorem 9.24). Let `x ∈ ℛ` lie below a later limit time `s₂`, `s₁ < t(x)` a limit time,
`g = min(t(x) - s₁, s₂ - t(x))` and `r = min(e/(2n), √(min(τ₀, g/8)))`. Take `U` from
`exists_nhds_worldline_sliceBall_univ` at `D = r/2` and time width `δ = min((r/2)², g/4)`. For
`q ∈ U` and a family converging to `q` with row radius `> e`, `nashRow_eventually_rows_thm924`
and `thm924` give `P°(q; r/2, -(r/2)², T*) ⊆ ℛ*`; the worldline point `x(t(q)) ∈ B(q, r/2)`
survives to `t(x)`, so assertion (a) forces `t(x) < t(q) + T*` and `x ∈ P°(q; r/2, -(r/2)², T*)`. -/
theorem nashRow_neighbourhood_core {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T) (x : (P none).flow.SpaceTime)
    (hxB : ∃ s ∈ (P none).times, (x.time : ℝ) < s) (hxR : x ∈ (P none).flow.regularPart)
    {e : ℝ} (hepos : 0 < e) :
    ∃ U ∈ 𝓝 x, ∀ q ∈ U, ∀ zs : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend q zs o).time) (fun o => (extend q zs o).point) W →
      (∀ᶠ k in atTop, ENNReal.ofReal e < (ρ k).radius (zs k)) →
      x ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' := by
  obtain ⟨s₂, hs₂P, hts₂⟩ := hxB
  have hs₂ : s₂ ∈ I none := (P none).subset hs₂P
  have htI : (x.time : ℝ) ∈ I none := (P none).subset x.time.2
  obtain ⟨s₁, hs₁, hs₁t⟩ := hS.leftOpen none _ htI
  set t : ℝ := (x.time : ℝ) with ht_def
  set g : ℝ := min (t - s₁) (s₂ - t) with hg_def
  have hg : 0 < g := lt_min (by linarith) (by linarith)
  have hg1 : g ≤ t - s₁ := min_le_left _ _
  have hg2 : g ≤ s₂ - t := min_le_right _ _
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast NeZero.one_le
  have hc : 0 < min τ₀ (g / 8) := lt_min hτ₀ (by linarith)
  set r : ℝ := min (e / (2 * Module.finrank ℝ E)) (Real.sqrt (min τ₀ (g / 8))) with hr_def
  have hr : 0 < r := lt_min (by positivity) (Real.sqrt_pos.2 hc)
  have hr1 : r ≤ e / (2 * Module.finrank ℝ E) := min_le_left _ _
  have hr2 : r ^ 2 ≤ min τ₀ (g / 8) := sq_le_of_le_sqrt' hr.le hc.le (min_le_right _ _)
  have hrτ : r ^ 2 ≤ τ₀ := hr2.trans (min_le_left _ _)
  have hrg : r ^ 2 ≤ g / 8 := hr2.trans (min_le_right _ _)
  have hnr : (Module.finrank ℝ E : ℝ) * r ≤ e := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Module.finrank ℝ E)).1 hr1
    nlinarith
  set δ : ℝ := min ((r / 2) ^ 2) (g / 4) with hδ_def
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have hδ1 : δ ≤ (r / 2) ^ 2 := min_le_left _ _
  have hδ2 : δ ≤ g / 4 := min_le_right _ _
  have hIx : (P none).times ∈ 𝓝 t :=
    mem_of_superset (Ioo_mem_nhds hs₁t hts₂) fun s hs =>
      hS.fullyDefined none ((hS.ordConnected none).out hs₁ hs₂ ⟨hs.1.le, hs.2.le⟩)
  have hev := exists_nhds_worldline_sliceBall_univ (P none).flow (hS.ordConnected_times none)
    (hIn none) (hS.regularPartsCompatible' none) hxR hIx (half_pos hr) hδ
  refine ⟨_, hev, fun q hq zs hzs hrad => ?_⟩
  obtain ⟨hqt, hqR, γ, hγw, hγx, hγq⟩ := hq
  have hqt' := abs_lt.mp hqt
  have hr6 : r ^ 2 ≤ min τ₀ ((((extend q zs none).time : ℝ) - s₁) / 6) := by
    refine le_min hrτ ?_
    change r ^ 2 ≤ ((q.time : ℝ) - s₁) / 6
    linarith
  have hlo : s₁ < ((extend q zs none).time : ℝ) - r ^ 2 := by
    change s₁ < (q.time : ℝ) - r ^ 2
    linarith
  have hhi : ((extend q zs none).time : ℝ) + r ^ 2 < s₂ := by
    change (q.time : ℝ) + r ^ 2 < s₂
    linarith
  obtain ⟨α, hα, hP⟩ := nashRow_eventually_rows_thm924 hS hIn hτ₀ ρ hTop (extend q zs) hzs
    hs₁ hs₂ hr hnr hr6 hlo hhi hrad
  obtain ⟨-, h', Tstar, hT, hsub, -, -, hab⟩ := thm924 hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' q zs hzs ⟨s₂, hs₂, by linarith⟩
    (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) (((r / 2) ^ 2)⁻¹) α (half_pos hr) (by positivity)
    (by positivity) hα hP
  set 𝓢 := regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' none with h𝓢
  have hτ : 𝓢.time (γ q.time) = q.time := hγq.1
  -- `t(x) < t(q) + T*`, by assertion (a) at the worldline point `y = x(t(q))`
  have key : (x.time : ℝ) < q.time + Tstar := by
    rcases le_or_gt (x.time : ℝ) q.time with h | h
    · linarith [hT.1]
    by_contra hcon
    push Not at hcon
    have hlt : Tstar < (r / 2) ^ 2 := by linarith
    have hg' : ∃ s ∈ I none, (q.time : ℝ) + Tstar < s := ⟨s₂, hs₂, by linarith⟩
    have hy : γ q.time ∈ 𝓢.openParabolicNbhd ⟨q, h'⟩ (r / 2) ((r / 2) ^ 2) Tstar := by
      refine ⟨𝓢.sliceBall_subset_parabolicNbhd (by positivity) hT.1.le hγq, ?_⟩
      change 𝓢.time (γ q.time) ∈ Ioo ((q.time : ℝ) - (r / 2) ^ 2) (q.time + Tstar)
      rw [hτ]
      exact ⟨by linarith [sq_nonneg (r / 2)], by linarith [hT.1]⟩
    refine (hab hlt hg').1 _ hy ⟨γ (q.time + Tstar), γ, ?_, ?_, rfl⟩
    · rw [hτ]
      refine hγw.mono (uIcc_subset_uIcc right_mem_uIcc ?_)
      rw [mem_uIcc]
      exact Or.inr ⟨by linarith [hT.1], by linarith⟩
    · rw [hτ]
  -- `x ∈ P°(q; r/2, -(r/2)², T*) ⊆ ℛ*`
  refine hsub ⟨⟨x, hxR⟩, ⟨?_, ?_⟩, rfl⟩
  · rw [RicciFlowSpacetime.mem_parabolicNbhd]
    refine ⟨γ q.time, hγq, x.time, ⟨?_, key.le⟩, γ, ?_, ?_, hγx⟩
    · change (q.time : ℝ) - (r / 2) ^ 2 ≤ x.time
      linarith
    · rw [hτ, uIcc_comm]
      exact hγw
    · rw [hτ]
  · change (x.time : ℝ) ∈ Ioo ((q.time : ℝ) - (r / 2) ^ 2) (q.time + Tstar)
    exact ⟨by linarith, key⟩

/-- **`NashRowNeighbourhoodSmoothStatement'`** (l.4848–4859, Bamler II Theorem 9.24):
`x ∈ ℛ*(κ ∘ η) ⊆ ℛ` below the top (`nashRow_smoothSet_subset_regularPart`), and
`nashRow_neighbourhood_core` along `κ` at a real threshold `e ∈ (0, ε)`. -/
theorem nashRowNeighbourhoodSmooth' : NashRowNeighbourhoodSmoothStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop κ η hκ hη x hxB hx ε hε
  have hxR := nashRow_smoothSet_subset_regularPart (hS.comp_strictMono (hκ.comp hη))
    (fun o => hIn (o.map (κ ∘ η))) hxB hx
  obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨T, hT⟩ := hTop
  obtain ⟨U, hU, hUb⟩ := nashRow_neighbourhood_core (hS.comp_strictMono hκ)
    (fun o => hIn (o.map κ)) hτ₀ (fun k => ρ (κ k)) ⟨T, fun k => hT _⟩ x hxB hxR
    (ENNReal.ofReal_pos.mp he)
  exact ⟨U, hU, fun q hq zs hzs hrad => hUb q hq zs hzs (hrad.mono fun k hk => heε.trans hk)⟩

/-- **`NashSubseqRadiusStatement'` over the modulus child alone.** -/
theorem nashSubseqRadius'_of_modulus (hmod : NashRowRadiusModulusStatement'.{u} E) :
    NashSubseqRadiusStatement'.{u} E :=
  nashSubseqRadius'_of_extensionChildren hmod nashRowNeighbourhoodSmooth'

end RicciFlow.Bamler.Structure
