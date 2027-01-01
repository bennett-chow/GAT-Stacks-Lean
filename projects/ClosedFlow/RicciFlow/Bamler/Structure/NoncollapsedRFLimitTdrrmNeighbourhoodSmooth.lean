/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmNeighbourhood
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmSmooth
import RicciFlow.Bamler.MetricFlow.ParabolicLimitTheorem924
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicK

/-! # The smooth neighbourhood child of `Lem_tdrrm`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4848–4859, citing
Bamler II `SYNConvParabNbhd` (journal Theorem 9.24, `synthflow31-arxiv-2.tex` l.6202).
`NoncollapsedRFLimitTdrrmNeighbourhoodSmoothStatement` is proved.

* `exists_nhds_worldline_sliceBall` (Bamler II Theorem 9.12, chart topology): near a regular
  point `x` at an interior time, every point `q` is regular, and the chart worldline of `x`
  reaches the time of `q` inside the slice ball `B(q, D)`.
* `NoncollapsedRFLimit.eventually_rows_thm924`: the row hypotheses `hP` of `thm924` at a scale
  fixed by `x` and `ε` (the construction of `noncollapsedRFLimitTdrrmSmooth`).
* `noncollapsedRFLimitTdrrmNeighbourhoodSmooth`: `thm924` along `κ` at `q`, with assertion (a)
  at the worldline point `x(t(q))` when `t(q) < t(x)`.

Box #6, `bamStruct_thm_2_5*`, `RadiusTransfer`, `NashTransfer`, `Cor_RRstar_RR`,
`Box210NullEveryStatement`, the star covers and `ℛ = ℛ*` are not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Bamler.Volume
open RicciFlow.Geometry
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

section Topology

variable {I : Set ℝ} (F : MetricFlow.{0} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **Chart worldlines reach nearby points** (Bamler II, Theorem 9.12: the chart topology of `ℛ`
is the subspace topology). Let `x ∈ ℛ` with `I` a neighbourhood of `t(x)`. For `D, δ > 0`, every
point `q` near `x` is regular with `|t(q) - t(x)| < δ`, and the chart worldline `γ` of `x`
reaches the time `t(q)` in the slice ball `B(q, D)`: in a regular chart `φ` at `x`, the chart
distance `d_{g'_s}(a, b)` tends to `0` as `(s, b) → (t(x), a)`. -/
theorem exists_nhds_worldline_sliceBall {x : F.SpaceTime} (hx : x ∈ F.regularPart)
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

/-! ## The row hypotheses of Theorem 9.24 -/

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The row hypotheses of Theorem 9.24 at a uniform scale** (the construction of
`noncollapsedRFLimitTdrrmSmooth`). Let row points converge to `X none` within `𝔉`, with
`r_Rm > e ≥ n ρ` eventually, `ρ ≤ r`, `ρ² < -t(X none)` and `t(X none) - r²` a limit time. The
uniform Nash floor (`box210BoundsRowFloor`) and the row charts (`exists_rowRegularChart`,
`regularClauses_of_bounds`) give, for large `k`, `P°(X_k; ρ/2, -(ρ/2)², (ρ/2)²)` unscathed in the
regular part of the row with `|Rm| ≤ (ρ/2)⁻²` and `|B(X_k, ρ/2)| ≥ α > 0`. -/
theorem eventually_rows_thm924 (hI : ∀ o, (L.pairs o).times.OrdConnected)
    (hIn : ∀ o, (L.pairs o).times.Nontrivial) (hcompat : RegularPartsCompatible L.pairs)
    (X : ∀ o, (L.pairs o).flow.SpaceTime)
    (hconv : L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅)
    {r ρ e : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hnρ : (n : ℝ) * ρ ≤ e)
    (hρt : ρ ^ 2 < -((X none).time : ℝ))
    (hbase : ((X none).time : ℝ) - r ^ 2 ∈ L.limit.times)
    (hrad : ∀ᶠ k in atTop, ENNReal.ofReal e < L.rowRadius k (X (some k))) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ k in atTop, ∃ h : X (some k) ∈ (L.pairs (some k)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some k)).IsOpenUnscathed ⟨X (some k), h⟩ (ρ / 2)
        ((ρ / 2) ^ 2) ((ρ / 2) ^ 2) ∧
      (regularSpacetime hI hIn hcompat (some k)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some k)).openParabolicNbhd ⟨X (some k), h⟩ (ρ / 2)
          ((ρ / 2) ^ 2) ((ρ / 2) ^ 2)) ((ρ / 2) ^ 2)⁻¹ ∧
      ENNReal.ofReal α ≤ regularBallVolume hI hIn hcompat (some k) (X (some k)) (ρ / 2) := by
  have hS' := L.toSetting (empty_subset L.J)
  obtain ⟨B, hB⟩ := box210BoundsRowFloor L (fun o => (X o).time) (fun o => (X o).point) hconv
    (r ^ 2) (pow_pos hr 2) hbase
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  refine ⟨noncollapseVolumeConstant n * Real.exp (-B) * (ρ / 2) ^ n,
    by have := noncollapseVolumeConstant_pos n; positivity, ?_⟩
  filter_upwards [hB, eventually_sub_sq_mem_times hS' X hbase hTt (sq_nonneg r), hrad,
    hTt.eventually (eventually_lt_nhds (show ((X none).time : ℝ) < -ρ ^ 2 by linarith))]
    with k hN hk hkc hk2
  have hlow : ((X (some k)).time : ℝ) - r ^ 2 ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.pairs (some k)).subset hk.1
  have htk : ((X (some k)).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.pairs (some k)).subset (X (some k)).time.2
  have hslab : Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆
      limitTimes (L.toSmoothSeq.T k) :=
    (limitTimes_ordConnected _).out hlow htk
  have hcurv : ENNReal.ofReal ((n : ℝ) * ρ) < L.rowRadius k (X (some k)) :=
    (ENNReal.ofReal_le_ofReal hnρ).trans_lt hkc
  have hwin : Icc (((X (some k)).time : ℝ) - ρ ^ 2) ((X (some k)).time + ρ ^ 2) ⊆
      limitTimes (L.toSmoothSeq.T k) := by
    intro y hy
    have hρr2 : ρ ^ 2 ≤ r ^ 2 := by nlinarith
    refine ⟨by linarith [hy.2], ?_⟩
    exact (ENNReal.ofReal_le_ofReal (by linarith [hy.1])).trans_lt hlow.2
  obtain ⟨ψ, y, ht, he, hb, hw⟩ :=
    L.exists_rowRegularChart k (X (some k)) hρ (by linarith) hcurv hslab hwin hN
  have hcl := regularClauses_of_bounds hI hIn hcompat ψ y ht hρ hb hw
  rw [he] at hcl
  unfold RegularUnscathed RegularCurvatureBound at hcl
  obtain ⟨hreg, ⟨_h₁, hU⟩, ⟨_h₂, hRm⟩, hvol⟩ := hcl
  exact ⟨hreg, hU.isOpenUnscathed, fun φ hφ p hp =>
    hRm φ hφ p (RicciFlowSpacetime.openParabolicNbhd_subset_parabolicNbhd _ _ _ _ _ hp), hvol⟩

end NoncollapsedRFLimit

/-! ## The assembly -/

/-- **`NoncollapsedRFLimitTdrrmNeighbourhoodSmoothStatement`** (l.4848–4859, Bamler II Theorem
9.24). `x ∈ ℛ*(κ ∘ η) ⊆ ℛ`. With `r² = (t(x) - s₀)/2` for a limit time `s₀ < t(x)` and
`ρ = min(e/(2n), r, 1, -t(x)/4)`, `e < ε`, take `U` from `exists_nhds_worldline_sliceBall` at
`D = ρ/2` and time width `δ = min(r², (ρ/2)², -t(x)/2)`. For `q ∈ U` the rows give the hypotheses
of `thm924` along `κ` (`eventually_rows_thm924`), so `P°(q; ρ/2, -(ρ/2)², T*) ⊆ ℛ*(κ)`. The
worldline point `y = x(t(q)) ∈ B(q, ρ/2)` survives to `t(x)`; if `t(x) ≥ t(q) + T*` then
`T* < (ρ/2)²` and `y` would survive until `t(q) + T*`, against assertion (a). So
`t(x) < t(q) + T*` and `x ∈ P°(q; ρ/2, -(ρ/2)², T*)`. -/
theorem noncollapsedRFLimitTdrrmNeighbourhoodSmooth :
    NoncollapsedRFLimitTdrrmNeighbourhoodSmoothStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn κ η hκ hη x hx ε hε
  have hxR := tdrrmSmoothSet_subset_regularPart L hS hIn (hκ.comp hη) hx
  obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hepos : 0 < e := ENNReal.ofReal_pos.mp he
  set L' := L.subseq κ hκ with hL'
  have hS' := L'.toSetting (empty_subset L'.J)
  -- the scales, fixed by `x` and `e`
  have htL : (x.time : ℝ) ∈ limitTimes Tinf := L.limit.subset x.time.2
  have ht0 : (x.time : ℝ) < 0 := htL.1
  obtain ⟨s₀, hs₀, hs₀t⟩ := limitTimes_leftOpen Tinf _ htL
  set r : ℝ := Real.sqrt (((x.time : ℝ) - s₀) / 2) with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = ((x.time : ℝ) - s₀) / 2 := Real.sq_sqrt (by linarith)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  set ρ : ℝ := min (e / (2 * n)) (min r (min 1 (-(x.time : ℝ) / 4))) with hρ_def
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min hr (lt_min one_pos (by linarith)))
  have hρ1 : ρ ≤ e / (2 * n) := min_le_left _ _
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ ≤ -(x.time : ℝ) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnρ : (n : ℝ) * ρ ≤ e := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hρ1
    nlinarith
  set δ : ℝ := min (r ^ 2) (min ((ρ / 2) ^ 2) (-(x.time : ℝ) / 2)) with hδ_def
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hδ1 : δ ≤ r ^ 2 := min_le_left _ _
  have hδ2 : δ ≤ (ρ / 2) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ -(x.time : ℝ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hIx : (L'.pairs none).times ∈ 𝓝 (x.time : ℝ) :=
    mem_of_superset ((isOpen_limitTimes _).mem_nhds htL) L.fullyDefined
  have hev := exists_nhds_worldline_sliceBall (L'.pairs none).flow
    (hS'.ordConnected_times none) (L'.pairs_nontrivial none) (hS'.regularPartsCompatible' none)
    hxR hIx (half_pos hρ) hδ
  refine ⟨_, hev, fun q hq zs hzs hrad => ?_⟩
  obtain ⟨hqt, hqR, γ, hγw, hγx, hγq⟩ := hq
  rw [NoncollapsedRFLimit.tdrrmSmoothSet, ← L.smoothSet_subseq_toSetting κ hκ hS hIn]
  set X := L.tdrrmSubseqPoint κ hκ q zs with hX
  have hconv := L.tdrrmConverges_subseq κ hκ q zs hzs
  rw [← hX] at hconv
  -- the times of `q`
  have hqt' := abs_lt.mp hqt
  have hτL : (q.time : ℝ) ∈ limitTimes Tinf := L.limit.subset q.time.2
  have hbase : ((X none).time : ℝ) - r ^ 2 ∈ L'.limit.times := by
    refine L.fullyDefined ((limitTimes_ordConnected _).out hs₀ hτL ⟨?_, ?_⟩)
    · change s₀ ≤ (q.time : ℝ) - r ^ 2
      linarith
    · change (q.time : ℝ) - r ^ 2 ≤ q.time
      linarith [sq_nonneg r]
  have hρt : ρ ^ 2 < -((X none).time : ℝ) := by
    change ρ ^ 2 < -(q.time : ℝ)
    nlinarith
  have hrad' : ∀ᶠ k in atTop, ENNReal.ofReal e < L'.rowRadius k (X (some k)) :=
    hrad.mono fun k hk => heε.trans hk
  obtain ⟨α, hα, hP⟩ := L'.eventually_rows_thm924 hS'.ordConnected_times L'.pairs_nontrivial
    hS'.regularPartsCompatible' X hconv hr hρ hρr hnρ hρt hbase hrad'
  have hext : extend (P := L'.pairs) (X none) (fun k => X (some k)) = X := by
    funext o
    cases o <;> rfl
  have hconv' : L'.C.PointConvergesWithin
      (fun o => (extend (P := L'.pairs) (X none) (fun k => X (some k)) o).time)
      (fun o => (extend (P := L'.pairs) (X none) (fun k => X (some k)) o).point) ∅ := by
    rw [hext]
    exact hconv
  have hXq : ((X none).time : ℝ) = q.time := rfl
  obtain ⟨s₁, hs₁, hts₁⟩ := limitTimes_exists_gt hτL
  obtain ⟨s₂, hs₂, hts₂⟩ := limitTimes_exists_gt htL
  have htop : ∃ s ∈ limitTimes Tinf, ((X none).time : ℝ) < s := ⟨s₁, hs₁, by linarith⟩
  obtain ⟨-, h', Tstar, hT, hsub, -, -, hab⟩ := thm924 hS' hS'.ordConnected_times
    L'.pairs_nontrivial hS'.regularPartsCompatible' (X none) (fun k => X (some k)) hconv' htop
    (ρ / 2) ((ρ / 2) ^ 2) ((ρ / 2) ^ 2) (((ρ / 2) ^ 2)⁻¹) α (half_pos hρ) (by positivity)
    (by positivity) hα hP
  set 𝓢 := regularSpacetime hS'.ordConnected_times L'.pairs_nontrivial
    hS'.regularPartsCompatible' none with h𝓢
  have hτ : 𝓢.time (γ q.time) = q.time := hγq.1
  -- `t(x) < t(q) + T*`, by assertion (a) at the worldline point `y = x(t(q))`
  have key : (x.time : ℝ) < q.time + Tstar := by
    rcases le_or_gt (x.time : ℝ) q.time with h | h
    · linarith [hT.1]
    by_contra hcon
    push Not at hcon
    have hlt : Tstar < (ρ / 2) ^ 2 := by linarith
    have hg : ∃ s ∈ limitTimes Tinf, ((X none).time : ℝ) + Tstar < s :=
      ⟨s₂, hs₂, by linarith⟩
    have hy : γ q.time ∈ 𝓢.openParabolicNbhd ⟨X none, h'⟩ (ρ / 2) ((ρ / 2) ^ 2) Tstar := by
      refine ⟨𝓢.sliceBall_subset_parabolicNbhd (by positivity) hT.1.le hγq, ?_⟩
      change 𝓢.time (γ q.time) ∈ Ioo ((q.time : ℝ) - (ρ / 2) ^ 2) (q.time + Tstar)
      rw [hτ]
      exact ⟨by linarith [sq_nonneg (ρ / 2)], by linarith [hT.1]⟩
    refine (hab hlt hg).1 _ hy ⟨γ (q.time + Tstar), γ, ?_, ?_, rfl⟩
    · rw [hτ]
      refine hγw.mono (uIcc_subset_uIcc right_mem_uIcc ?_)
      rw [mem_uIcc]
      exact Or.inr ⟨by linarith [hT.1], by linarith⟩
    · rw [hτ]
  -- `x ∈ P°(q; ρ/2, -(ρ/2)², T*) ⊆ ℛ*(κ)`
  refine hsub ⟨⟨x, hxR⟩, ⟨?_, ?_⟩, rfl⟩
  · rw [RicciFlowSpacetime.mem_parabolicNbhd]
    refine ⟨γ q.time, hγq, x.time, ⟨?_, key.le⟩, γ, ?_, ?_, hγx⟩
    · change (q.time : ℝ) - (ρ / 2) ^ 2 ≤ x.time
      linarith
    · rw [hτ, uIcc_comm]
      exact hγw
    · rw [hτ]
  · change (x.time : ℝ) ∈ Ioo ((q.time : ℝ) - (ρ / 2) ^ 2) (q.time + Tstar)
    exact ⟨by linarith, key⟩

end RicciFlow.Bamler.Structure
