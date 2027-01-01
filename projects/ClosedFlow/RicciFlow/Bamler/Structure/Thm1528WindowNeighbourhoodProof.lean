/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528WindowModulusProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmNeighbourhoodSmooth
import RicciFlow.Bamler.Structure.LimitRowWindowRowChart
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.MetricFlow.ParabolicLimitTheorem924
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses

/-! # The neighbourhood claim of `Lem_tdrrm` on limit-row windows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4848–4859, citing
Bamler II `SYNConvParabNbhd` (journal Theorem 9.24, `thm924`). Lane C's proved
`noncollapsedRFLimitTdrrmNeighbourhoodSmooth`, ported to the window rows.

* `exists_nhds_worldline_sliceBall_univ` — Lane C's `exists_nhds_worldline_sliceBall` (Bamler
  II Theorem 9.12, chart topology) for metric flows in any universe (Lane C's is in universe `0`).
* `selbr_window_rows_thm924` — the row hypotheses of `thm924` at a scale `ρ/2` fixed in advance,
  for window families with row radius `> e ≥ n ρ`: the proved row chart
  `limitRowWindowRowChart`, the P-star neighbourhood `limitRowWindowParabolicNeighborhood` with
  the waiting-time Nash floor, and `regularClauses_of_bounds`.
* `selbr_window_neighbourhood_core` — the neighbourhood claim on one window for the original
  row radius, with a real threshold `e > 0`.

## Headlines

* `thm1528WindowNeighbourhood` — `Thm1528WindowNeighbourhoodStatement`, proved.
* `thm1560WindowSmooth`, `thm1560WindowModulus`, `thm1560WindowNeighbourhood` — the three
  slab-radius children, proved: away from the slab ends a slab radius bound is an original radius
  bound (`selbr_ofReal_le_rowRadius_of_slab`), and the slab rows carry `shiftMetric`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Geometry
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Topology

variable {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **Chart worldlines reach nearby points** (Bamler II, Theorem 9.12: the chart topology of `ℛ`
is the subspace topology). Let `x ∈ ℛ` with `I` a neighbourhood of `t(x)`. For `D, δ > 0`, every
point `q` near `x` is regular with `|t(q) - t(x)| < δ`, and the chart worldline `γ` of `x`
reaches the time `t(q)` in the slice ball `B(q, D)`: in a regular chart `φ` at `x`, the chart
distance `d_{g'_s}(a, b)` tends to `0` as `(s, b) → (t(x), a)`. -/
theorem exists_nhds_worldline_sliceBall_univ {x : F.SpaceTime} (hx : x ∈ F.regularPart)
    (hIx : I ∈ 𝓝 (x.time : ℝ)) {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 x, |(q.time : ℝ) - x.time| < δ ∧ ∃ hq : q ∈ F.regularPart,
      ∃ γ : ℝ → F.regularPart,
        (F.regularPartSpacetime hI hIn hc).IsWorldlineOn γ (uIcc (x.time : ℝ) q.time) ∧
        γ x.time = ⟨x, hx⟩ ∧
          γ q.time ∈ (F.regularPartSpacetime hI hIn hc).sliceBall ⟨q, hq⟩ D := by
  classical
  obtain ⟨φ, hφ, hxr⟩ := id hx
  obtain ⟨⟨a, t₀⟩, hp₀⟩ := φ.mem_range_toSpacetimeChart hφ hxr
  subst hp₀
  have hφn : φ.times ∈ 𝓝 (t₀ : ℝ) := by rwa [nhdsWithin_eq_nhds.2 hIx] at hφ
  -- a window `[c, d]` of `φ.times` around `t(x)`, on which the chart distances are continuous
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hφn
  have hcm : (t₀ : ℝ) - r / 2 ∈ φ.times := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hdm : (t₀ : ℝ) + r / 2 ∈ φ.times := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hcd : (t₀ : ℝ) - r / 2 ≤ t₀ + r / 2 := by linarith
  have hcont := ((φ.isRicciFlowOn.locallySmooth _ hcm _ hdm hcd).metricFamilySmoothOn
    hcd).metricQuadratic_continuousOn_carrier
  have hmem : (t₀ : ℝ) ∈ Icc ((t₀ : ℝ) - r / 2) (t₀ + r / 2) := ⟨by linarith, by linarith⟩
  have hdist := RicciFlow.Geometry.eventually_riemannianEDistOf_lt_of_continuousOn φ.metric
    hmem hcont a (ENNReal.ofReal_pos.2 hD)
  rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds (by linarith) (by linarith))] at hdist
  have hg : Tendsto (fun p : φ.Carrier × φ.openTimes => (((p.2 : ℝ)), p.1)) (𝓝 (a, t₀))
      (𝓝 (t₀ : ℝ) ×ˢ 𝓝 a) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto _).prodMk
      (continuous_fst.tendsto _)
  have htime : ∀ᶠ p : φ.Carrier × φ.openTimes in 𝓝 (a, t₀), |(p.2 : ℝ) - t₀| < δ := by
    have h := ((continuous_subtype_val.comp continuous_snd).tendsto (a, t₀)).eventually
      (Metric.ball_mem_nhds ((t₀ : ℝ)) hδ)
    exact h.mono fun p hp => by rwa [Real.dist_eq] at hp
  rw [← φ.toSpacetimeChart.isOpenEmbedding.map_nhds_eq, eventually_map]
  filter_upwards [hg.eventually hdist, htime] with ⟨b, s⟩ hbs hts
  -- the chart worldline `r ↦ φ(a, r)`
  let ψ := φ.toRegularPartChart
  let γ : ℝ → F.regularPart := fun r' =>
    if h : r' ∈ φ.openTimes then ψ (a, ⟨r', h⟩) else ⟨_, hx⟩
  have hγ : ∀ (r' : ℝ) (h : r' ∈ φ.openTimes), γ r' = ψ (a, ⟨r', h⟩) := fun r' h => by
    simp [γ, h]
  have hq := φ.toSpacetimeChart_mem_regularPart (b, s)
  refine ⟨hts, hq, γ, fun r' hr' => ⟨ψ, ⟨φ, rfl⟩, a, ?_⟩, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r'' hr''
    have h' : r'' ∈ φ.openTimes := φ.ordConnected_openTimes.uIcc_subset t₀.2 s.2 hr''
    exact ⟨h', hγ r'' h'⟩
  · exact (hγ _ t₀.2).trans (Subtype.ext rfl)
  · have h1 := (F.regularPartSpacetime hI hIn hc).sliceEDist_le (φ := ψ) ⟨φ, rfl⟩ b a s rfl
    have hbs' : DifferentialGeometry.riemannianEDistOf (φ.metric s) a b < ENNReal.ofReal D := hbs
    have hmemb : ψ (a, s) ∈ (F.regularPartSpacetime hI hIn hc).sliceBall ⟨_, hq⟩ D :=
      ⟨rfl, h1.trans_lt ((DifferentialGeometry.riemannianEDistOf_comm _ _ _).trans_lt hbs')⟩
    exact (show γ (s : ℝ) ∈ (F.regularPartSpacetime hI hIn hc).sliceBall ⟨_, hq⟩ D by
      rw [hγ _ s.2]
      exact hmemb)

end Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The row hypotheses of Theorem 9.24 on a window -/

/-- **The row hypotheses of Theorem 9.24 at a scale fixed in advance** (the window form of Lane
C's `NoncollapsedRFLimit.eventually_rows_thm924`). Let a window family converge within the window
correspondence, with original row radius `> e ≥ n ρ` eventually, `ρ² ≤ 1` and
`[t(X_∞) - ρ², t(X_∞) + ρ²] ⊂ (a, 0)` strictly. The P-star neighbourhood of the poles
(`limitRowWindowParabolicNeighborhood`) and the waiting-time Nash budget give one entropy floor
`-B` at scale `ρ²`; the row chart `limitRowWindowRowChart` has the bounds of Definition 9.20 at
scale `ρ`, so (`regularClauses_of_bounds`) for large `k` the parabolic neighbourhood
`P°(X_k; ρ/2, -(ρ/2)², (ρ/2)²)` is unscathed in the regular part with `|Rm| ≤ (ρ/2)⁻²` and
`|B(X_k, ρ/2)| ≥ α > 0`. -/
theorem selbr_window_rows_thm924 [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0))
    {ρ e : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ^ 2 ≤ 1) (hnρ : (Module.finrank ℝ E : ℝ) * ρ ≤ e)
    (hlo : a + ρ ^ 2 < ((W none).time : ℝ)) (hhi : ((W none).time : ℝ) < -ρ ^ 2)
    (hrad : ∀ᶠ k in atTop, ENNReal.ofReal e <
      selbrRowRadius Z (φ (k + M)) (W (some k)).point.val ((W (some k)).time : ℝ)) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ k in atTop,
      ∃ h : W (some k) ∈ (limitRowWindow Z φ R M a (some k)).flow.regularPart,
      (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        ).IsOpenUnscathed ⟨W (some k), h⟩ (ρ / 2) ((ρ / 2) ^ 2) ((ρ / 2) ^ 2) ∧
      (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        ).RmBoundedOn ((regularSpacetime hS.ordConnected_times hIn
          hS.regularPartsCompatible' (some k)).openParabolicNbhd ⟨W (some k), h⟩ (ρ / 2)
            ((ρ / 2) ^ 2) ((ρ / 2) ^ 2)) ((ρ / 2) ^ 2)⁻¹ ∧
      ENNReal.ofReal α ≤ regularBallVolume hS.ordConnected_times hIn
        hS.regularPartsCompatible' (some k) (W (some k)) (ρ / 2) := by
  obtain ⟨A, Tm, hmem⟩ := limitRowWindowParabolicNeighborhood Y Z hlim φ R C hZ a M hS W hconv
  have htime : Tendsto (fun k => ((W (some k)).time : ℝ)) atTop (𝓝 ((W none).time : ℝ)) :=
    hconv.1
  have hstart : Tendsto (fun k => (Z (φ (k + M))).shiftStart) atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot Z hlim).comp
      (hZ.1.tendsto_atTop.comp (tendsto_add_atTop_nat M))
  let B := waitingTransportNashBudget (Module.finrank ℝ E) Y (A / NNReal.sqrt 1) (Tm / 1)
  refine ⟨noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-B) *
    (ρ / 2) ^ Module.finrank ℝ E, by
      have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
      positivity, ?_⟩
  filter_upwards [hrad, hmem, htime.eventually (eventually_gt_nhds hlo),
    htime.eventually (eventually_lt_nhds hhi),
    hstart.eventually (eventually_lt_atBot (min a (-(Tm : ℝ) - 2)))]
    with k hck hmk hk₁ hk₂ hsk
  set X := Z (φ (k + M)) with hX
  have hss : X.shiftStart < a := hsk.trans_le (min_le_left _ _)
  have hsm : X.shiftStart < -(Tm : ℝ) - 2 := hsk.trans_le (min_le_right _ _)
  have heq : splittingStart X.T X.tolerance 1 = X.shiftStart + X.T := by
    rw [LimitRow.shiftStart_eq]; ring
  have hT : X.T ∈ X.D.carrier := X.window ⟨X.start_lt.le, le_rfl⟩
  have ht : X.T + ((W (some k)).time : ℝ) ∈ X.D.carrier :=
    X.window ⟨by rw [heq]; linarith only [hss, hk₁, sq_nonneg ρ],
      by linarith only [hk₂, sq_nonneg ρ]⟩
  have hwait : splittingStart X.T X.tolerance 1 ≤ X.T - Tm - 2 * ((1 : ℝ≥0) : ℝ) := by
    rw [heq, NNReal.coe_one]; linarith only [hsm]
  have hN := pointedNashEntropy_ge_of_original_parabolicNeighborhood X.S X.interval
    X.regular X.flow X.kernel ⟨X.T, hT⟩ ⟨_, ht⟩ A Tm 1 one_pos X.window hwait
    (by simp) X.start_le_sub_one hρ (by simpa using hρ1) X.p
    (limitRowWindowRowPoint Z φ R M a k (W (some k))) (hmk hT ht _) X.entropy
  have hcurv : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ρ) < curvatureRadius
      (Z (φ (k + M))).S (limitRowWindowRowPoint Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time) :=
    (ENNReal.ofReal_le_ofReal hnρ).trans_lt hck
  obtain ⟨ψ, y, hty, he, hb, hw⟩ := limitRowWindowRowChart Z φ R M a k (W (some k)) ρ B hρ hcurv
    (fun s hs => ⟨by linarith only [hs.1, hk₁], by linarith only [hs.2, hk₂]⟩)
    (by linarith only [hss, hk₁]) hN
  have hcl := regularClauses_of_bounds hS.ordConnected_times hIn hS.regularPartsCompatible' ψ y
    hty hρ hb hw
  rw [he] at hcl
  unfold RegularUnscathed RegularCurvatureBound at hcl
  obtain ⟨hreg, ⟨_h₁, hU⟩, ⟨_h₂, hRm⟩, hvol⟩ := hcl
  exact ⟨hreg, hU.isOpenUnscathed, fun φ hφ p hp =>
    hRm φ hφ p (RicciFlowSpacetime.openParabolicNbhd_subset_parabolicNbhd _ _ _ _ _ hp), hvol⟩

/-! ## The neighbourhood claim on one window -/

/-- `ρ ≤ √c` gives `ρ² ≤ c`. -/
theorem sq_le_of_le_sqrt' {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (h : ρ ≤ Real.sqrt c) :
    ρ ^ 2 ≤ c :=
  calc ρ ^ 2 ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ hρ h 2
    _ = c := Real.sq_sqrt hc

/-- **The neighbourhood claim on one window, original row radius** (l.4848–4859, Bamler II
Theorem 9.24; Lane C's `noncollapsedRFLimitTdrrmNeighbourhoodSmooth`). Let `x` be a regular point
of the window limit at time `t ∈ (a, 0)` and `e > 0`. With
`ρ = min(e/(2n), 1, √((t - a)/4), √(-t/4))`, take `U` from
`exists_nhds_worldline_sliceBall_univ` at `D = ρ/2` and time width
`δ = min((ρ/2)², (t - a)/4, -t/4)`. For a family converging to `q ∈ U` with row radius `> e`,
`selbr_window_rows_thm924` and `thm924` give `P°(q; ρ/2, -(ρ/2)², T*) ⊆ ℛ*`. The worldline point
`y = x(t(q)) ∈ B(q, ρ/2)` survives to `t(x)`, so assertion (a) forces `t(x) < t(q) + T*`, and
`x ∈ P°(q; ρ/2, -(ρ/2)², T*)`. -/
theorem selbr_window_neighbourhood_core [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} (ha : a < 0) {M : ℕ}
    (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (x : (limitRowWindow Z φ R M a none).flow.SpaceTime)
    (hxR : x ∈ (limitRowWindow Z φ R M a none).flow.regularPart) {e : ℝ} (hepos : 0 < e) :
    ∃ U ∈ 𝓝 x, ∀ X' : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime, X' none ∈ U →
      (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
        (fun o => (X' o).time) (fun o => (X' o).point) (∅ ∩ Ioo a 0) →
      (∀ᶠ k in atTop, ENNReal.ofReal e <
        selbrRowRadius Z (φ (k + M)) (X' (some k)).point.val ((X' (some k)).time : ℝ)) →
      x ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
        hS.ordConnected_times (limitRowWindow_nontrivial ha hlt hS)
        hS.regularPartsCompatible' := by
  have hIn := limitRowWindow_nontrivial ha hlt hS
  have htw : (x.time : ℝ) ∈ Ioo a 0 := x.time.2.1.2
  set t : ℝ := (x.time : ℝ) with ht_def
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast NeZero.one_le
  have hc1 : 0 < (t - a) / 4 := by linarith [ht_def, htw.1]
  have hc2 : 0 < -t / 4 := by linarith [ht_def, htw.2]
  set ρ : ℝ := min (e / (2 * Module.finrank ℝ E)) (min 1 (min (Real.sqrt ((t - a) / 4))
    (Real.sqrt (-t / 4)))) with hρ_def
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min one_pos (lt_min (Real.sqrt_pos.2 hc1)
    (Real.sqrt_pos.2 hc2)))
  have hρ1 : ρ ≤ e / (2 * Module.finrank ℝ E) := min_le_left _ _
  have hρle1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρa : ρ ^ 2 ≤ (t - a) / 4 := sq_le_of_le_sqrt' hρ.le hc1.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρt : ρ ^ 2 ≤ -t / 4 := sq_le_of_le_sqrt' hρ.le hc2.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρsq1 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρle1
  have hnρ : (Module.finrank ℝ E : ℝ) * ρ ≤ e := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Module.finrank ℝ E)).1 hρ1
    nlinarith [ht_def]
  set δ : ℝ := min ((ρ / 2) ^ 2) (min ((t - a) / 4) (-t / 4)) with hδ_def
  have hδ : 0 < δ := lt_min (by positivity) (lt_min hc1 hc2)
  have hδ2 : δ ≤ (ρ / 2) ^ 2 := min_le_left _ _
  have hδ3 : δ ≤ (t - a) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ -t / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hIx : (limitRowWindow Z φ R M a none).times ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds htw) fun s hs => hS.fullyDefined none ⟨hs.2.le, hs⟩
  have hev := exists_nhds_worldline_sliceBall_univ (limitRowWindow Z φ R M a none).flow
    (hS.ordConnected_times none) (hIn none) (hS.regularPartsCompatible' none) hxR hIx
    (half_pos hρ) hδ
  refine ⟨_, hev, fun X' hq hconv hrad => ?_⟩
  obtain ⟨hqt, hqR, γ, hγw, hγx, hγq⟩ := hq
  set q := X' none with hq_def
  have hqt' := abs_lt.mp hqt
  have hlo : a + ρ ^ 2 < ((X' none).time : ℝ) := by
    change a + ρ ^ 2 < (q.time : ℝ)
    linarith [ht_def]
  have hhi : ((X' none).time : ℝ) < -ρ ^ 2 := by
    change (q.time : ℝ) < -ρ ^ 2
    linarith [ht_def]
  obtain ⟨α, hα, hP⟩ := selbr_window_rows_thm924 hlim hZ hS hIn X' hconv hρ hρsq1 hnρ hlo hhi
    hrad
  have hext : extend (P := limitRowWindow Z φ R M a) (X' none) (fun k => X' (some k)) = X' := by
    funext o
    cases o <;> rfl
  have hconv' : (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (extend (P := limitRowWindow Z φ R M a) (X' none) (fun k => X' (some k))
        o).time)
      (fun o => (extend (P := limitRowWindow Z φ R M a) (X' none) (fun k => X' (some k))
        o).point) (∅ ∩ Ioo a 0) := by
    rw [hext]
    exact hconv
  obtain ⟨-, h', Tstar, hT, hsub, -, -, hab⟩ := thm924 hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' (X' none) (fun k => X' (some k)) hconv'
    (limitRowWindow_htop (X' none))
    (ρ / 2) ((ρ / 2) ^ 2) ((ρ / 2) ^ 2) (((ρ / 2) ^ 2)⁻¹) α (half_pos hρ) (by positivity)
    (by positivity) hα hP
  set 𝓢 := regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' none with h𝓢
  have hτ : 𝓢.time (γ q.time) = q.time := hγq.1
  -- `t(x) < t(q) + T*`, by assertion (a) at the worldline point `y = x(t(q))`
  have key : (x.time : ℝ) < q.time + Tstar := by
    rcases le_or_gt (x.time : ℝ) q.time with h | h
    · linarith [ht_def, hT.1]
    by_contra hcon
    push Not at hcon
    have hlt' : Tstar < (ρ / 2) ^ 2 := by linarith [ht_def]
    have hg : ∃ s ∈ Iic (0 : ℝ) ∩ Ioo a 0, ((X' none).time : ℝ) + Tstar < s :=
      ⟨t / 2, ⟨show t / 2 ≤ 0 by linarith [ht_def, htw.2], by linarith [ht_def, htw.1],
        by linarith [ht_def, htw.2]⟩,
        by change (q.time : ℝ) + Tstar < t / 2; linarith [ht_def, htw.2]⟩
    have hy : γ q.time ∈ 𝓢.openParabolicNbhd ⟨X' none, h'⟩ (ρ / 2) ((ρ / 2) ^ 2) Tstar := by
      refine ⟨𝓢.sliceBall_subset_parabolicNbhd (by positivity) hT.1.le hγq, ?_⟩
      change 𝓢.time (γ q.time) ∈ Ioo ((q.time : ℝ) - (ρ / 2) ^ 2) (q.time + Tstar)
      rw [hτ]
      exact ⟨by linarith [ht_def, sq_nonneg (ρ / 2)], by linarith [ht_def, hT.1]⟩
    refine (hab hlt' hg).1 _ hy ⟨γ (q.time + Tstar), γ, ?_, ?_, rfl⟩
    · rw [hτ]
      refine hγw.mono (uIcc_subset_uIcc right_mem_uIcc ?_)
      rw [mem_uIcc]
      exact Or.inr ⟨by linarith [ht_def, hT.1], by linarith [ht_def]⟩
    · rw [hτ]
  -- `x ∈ P°(q; ρ/2, -(ρ/2)², T*) ⊆ ℛ*`
  refine hsub ⟨⟨x, hxR⟩, ⟨?_, ?_⟩, rfl⟩
  · rw [RicciFlowSpacetime.mem_parabolicNbhd]
    refine ⟨γ q.time, hγq, x.time, ⟨?_, key.le⟩, γ, ?_, ?_, hγx⟩
    · change (q.time : ℝ) - (ρ / 2) ^ 2 ≤ x.time
      linarith [ht_def]
    · rw [hτ, uIcc_comm]
      exact hγw
    · rw [hτ]
  · change (x.time : ℝ) ∈ Ioo ((q.time : ℝ) - (ρ / 2) ^ 2) (q.time + Tstar)
    exact ⟨by linarith [ht_def], key⟩

/-- **`Thm1528WindowNeighbourhoodStatement`** (l.4848–4859, on windows):
`selbr_window_neighbourhood_core` along `φ ∘ κ` at a real threshold below `ε`. -/
theorem thm1528WindowNeighbourhood : Thm1528WindowNeighbourhoodStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ a ha M hlt hS x hx ε hε
  obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨U, hU, hUb⟩ := selbr_window_neighbourhood_core hlim (isLimitRowSlabLimit_subseq hZ hκ)
    ha hlt hS x hx (ENNReal.ofReal_pos.mp he)
  exact ⟨U, hU, fun X' hX' hc' hrad => hUb X' hX' hc' (hrad.mono fun k hk => heε.trans hk)⟩

/-! ## The slab radius -/

/-- **`Thm1560WindowSmoothStatement`**: a slab radius `liminf > ofReal r > 0` at a limit time
`t ∈ (a, 0)` gives original radii `≥ ofReal ρ` for large indices, with
`ρ = min(r, √(min((t - a)/2, -t/2)))` (`selbr_ofReal_le_rowRadius_of_slab`), and
`selbrWindowSmooth_rowRadius` applies. -/
theorem thm1560WindowSmooth : Thm1560WindowSmoothStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ a ha M hlt hS X hconv hpos
  have htz : ((X none).time : ℝ) ∈ Ioo a 0 := (X none).time.2.1.2
  set tz : ℝ := ((X none).time : ℝ) with htz_def
  set c : ℝ := min ((tz - a) / 2) (-tz / 2) with hc_def
  have hcpos : 0 < c := lt_min (by linarith [htz.1]) (by linarith [htz.2])
  obtain ⟨r, -, hr0, hrv⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
  have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
  set ρ : ℝ := min r (Real.sqrt c) with hρ_def
  have hρ : 0 < ρ := lt_min hr (Real.sqrt_pos.mpr hcpos)
  have hρ2 : ρ ^ 2 ≤ c := sq_le_of_le_sqrt' hρ.le hcpos.le (min_le_right _ _)
  have hρv : ENNReal.ofReal ρ < liminf (fun k => selbrSlabRadius Z R (φ (κ (k + M)))
      (X (some k)).point.val ((X (some k)).time : ℝ)) atTop :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hrv
  have hc1 : c ≤ (tz - a) / 2 := min_le_left _ _
  have hc2 : c ≤ -tz / 2 := min_le_right _ _
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 tz) := hconv.1
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal ρ ≤ selbrRowRadius Z (φ (κ (k + M)))
      (X (some k)).point.val ((X (some k)).time : ℝ) := by
    filter_upwards [eventually_lt_of_lt_liminf hρv, Metric.tendsto_nhds.mp htime c hcpos]
      with k hk hd
    rw [Real.dist_eq, abs_lt] at hd
    refine selbr_ofReal_le_rowRadius_of_slab Z R _ _ hρ hk fun w hw => ⟨?_, ?_⟩
    · linarith [hlt k, hw.1, hd.1]
    · linarith [hw.2, hd.2]
  have hpos' : 0 < liminf (fun k => selbrRowRadius Z (φ (κ (k + M)))
      (X (some k)).point.val ((X (some k)).time : ℝ)) atTop :=
    (ENNReal.ofReal_pos.mpr hρ).trans_le (le_liminf_of_le (by isBoundedDefault) hev)
  exact selbrWindowSmooth_rowRadius hlim hZ κ hκ a ha M hlt hS X hconv hpos'

/-- **`Thm1560WindowModulusStatement`**: as `selbrWindowModulus_rowRadius`, from the spatial
modulus `selbr_window_spatial_modulus_gen` (in `shiftMetric`) and `curvatureRadius_le_of_close`
for the slab rows, whose metric at `s` is `shiftMetric s`. -/
theorem thm1560WindowModulus : Thm1560WindowModulusStatement.{u} E := by
  intro _ Y Z _ φ R C _ κ _ a ha M hlt hS X hconv hx ε hε
  by_cases htop : ε = ⊤
  · exact ⟨univ, univ_mem, fun X' _ _ => Eventually.of_forall fun k => by simp [htop]⟩
  set e := ε.toReal with he_def
  have hepos : 0 < e := ENNReal.toReal_pos hε.ne' htop
  have hεe : ε = ENNReal.ofReal e := (ENNReal.ofReal_toReal htop).symm
  set Cn : ℝ := 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) with hCn
  have hCpos : 0 < Cn := by positivity
  set δ : ℝ := min (e / 2) ((e / 2) ^ 2 / Cn) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hepos) (by positivity)
  obtain ⟨U, hU, hUb⟩ := selbr_window_spatial_modulus_gen hlt hS
    (limitRowWindow_nontrivial ha hlt hS) X hconv hx hδ
  have hct : Continuous fun w : (limitRowWindow Z (φ ∘ κ) R M a none).flow.SpaceTime =>
      |(w.time : ℝ) - (X none).time| :=
    continuous_abs.comp
      ((limitRowWindow Z (φ ∘ κ) R M a none).flow.continuous_time.sub continuous_const)
  have hUt : {w : (limitRowWindow Z (φ ∘ κ) R M a none).flow.SpaceTime |
      |(w.time : ℝ) - (X none).time| < δ} ∈ 𝓝 (X none) :=
    (isOpen_lt hct continuous_const).mem_nhds
      (by change |((X none).time : ℝ) - (X none).time| < δ; rw [sub_self, abs_zero]; exact hδ)
  refine ⟨U ∩ _, inter_mem hU hUt, fun X' hX' hc' => ?_⟩
  have hgap : Tendsto (fun k => |((X' (some k)).time : ℝ) - (X (some k)).time|) atTop
      (𝓝 |((X' none).time : ℝ) - (X none).time|) := (hc'.1.sub hconv.1).abs
  have hmem : ∀ (W : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime) (k : ℕ),
      ((W (some k)).time : ℝ) ∈ Icc (Z (φ (κ (k + M)))).shiftStart 0 := fun W k =>
    ((limitRowWindow Z (φ ∘ κ) R M a (some k)).subset (W (some k)).time.2).1
  filter_upwards [hUb X' hX'.1 hc', hgap.eventually (gt_mem_nhds hX'.2)] with k hk hkt
  have hd : riemannianEDistOf ((Z (φ (κ (k + M)))).shiftMetric ((X (some k)).time : ℝ))
      ((X (some k)).point.val : (Z (φ (κ (k + M)))).M)
      ((X' (some k)).point.val : (Z (φ (κ (k + M)))).M) < ENNReal.ofReal (e / 2) :=
    hk.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have ht : Cn * |((X' (some k)).time : ℝ) - (X (some k)).time| ≤ (e / 2) ^ 2 := by
    have h1 : |((X' (some k)).time : ℝ) - (X (some k)).time| ≤ (e / 2) ^ 2 / Cn :=
      hkt.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hCpos, mul_comm] at h1
  rw [hεe]
  exact curvatureRadius_le_of_close
    (limitRowWindowNashSupportRow' Z id R 0 0 (φ (κ (k + M)))).toNashSupportRow.solution
    ((Z (φ (κ (k + M)))).shift_isRicciFlowOn.isSolutionOn_of_ordConnected
      ordConnected_Icc (Z (φ (κ (k + M)))).shiftStart_lt subset_rfl)
    ordConnected_Icc subset_rfl _ _ (hmem X k) (hmem X' k) hepos hd ht

/-- **`Thm1560WindowNeighbourhoodStatement`**: a slab radius `> ε > ofReal e'` at times within
`c = min((t(x) - a)/4, -t(x)/4)` of `t(x)` gives an original radius `≥ ofReal e`,
`e = min(e', √c)` (`selbr_ofReal_le_rowRadius_of_slab`), and
`selbr_window_neighbourhood_core` applies at the threshold `e/2`. -/
theorem thm1560WindowNeighbourhood : Thm1560WindowNeighbourhoodStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ a ha M hlt hS x hx ε hε
  obtain ⟨e', -, he', he'ε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have he'pos : 0 < e' := ENNReal.ofReal_pos.mp he'
  have htw : (x.time : ℝ) ∈ Ioo a 0 := x.time.2.1.2
  set c : ℝ := min (((x.time : ℝ) - a) / 4) (-(x.time : ℝ) / 4) with hc_def
  have hcpos : 0 < c := lt_min (by linarith [htw.1]) (by linarith [htw.2])
  have hc1 : c ≤ ((x.time : ℝ) - a) / 4 := min_le_left _ _
  have hc2 : c ≤ -(x.time : ℝ) / 4 := min_le_right _ _
  set e : ℝ := min e' (Real.sqrt c) with he_def
  have hepos : 0 < e := lt_min he'pos (Real.sqrt_pos.mpr hcpos)
  have he2 : e ^ 2 ≤ c := sq_le_of_le_sqrt' hepos.le hcpos.le (min_le_right _ _)
  obtain ⟨U, hU, hUb⟩ := selbr_window_neighbourhood_core hlim (isLimitRowSlabLimit_subseq hZ hκ)
    ha hlt hS x hx (half_pos hepos)
  have hct : Continuous fun w : (limitRowWindow Z (φ ∘ κ) R M a none).flow.SpaceTime =>
      |(w.time : ℝ) - x.time| :=
    continuous_abs.comp
      ((limitRowWindow Z (φ ∘ κ) R M a none).flow.continuous_time.sub continuous_const)
  have hUt : {w : (limitRowWindow Z (φ ∘ κ) R M a none).flow.SpaceTime |
      |(w.time : ℝ) - x.time| < c} ∈ 𝓝 x :=
    (isOpen_lt hct continuous_const).mem_nhds
      (by change |(x.time : ℝ) - x.time| < c; rw [sub_self, abs_zero]; exact hcpos)
  refine ⟨U ∩ _, inter_mem hU hUt, fun X' hX' hc' hrad => hUb X' hX'.1 hc' ?_⟩
  have htime : Tendsto (fun k => ((X' (some k)).time : ℝ)) atTop (𝓝 ((X' none).time : ℝ)) :=
    hc'.1
  have hX't : |((X' none).time : ℝ) - x.time| < c := hX'.2
  have hnear : ∀ᶠ k in atTop, |((X' (some k)).time : ℝ) - x.time| < c :=
    (htime.sub_const _).abs.eventually (gt_mem_nhds hX't)
  filter_upwards [hrad, hnear] with k hk hd
  rw [abs_lt] at hd
  have hk' : ENNReal.ofReal e < selbrSlabRadius Z R (φ (κ (k + M))) (X' (some k)).point.val
      ((X' (some k)).time : ℝ) :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt (he'ε.trans hk)
  have hle := selbr_ofReal_le_rowRadius_of_slab Z R _ _ hepos hk' fun w hw =>
    ⟨by linarith [hlt k, hw.1, hd.1, htw.1], by linarith [hw.2, hd.2, htw.2]⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff hepos).mpr (half_lt_self hepos)).trans_le hle

end RicciFlow.Bamler.Structure
