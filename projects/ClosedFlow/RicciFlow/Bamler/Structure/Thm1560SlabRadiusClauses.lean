/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LimitRadiusProof
import RicciFlow.Bamler.Structure.Thm1528WindowNeighbourhoodProof
import RicciFlow.Bamler.MetricFlow.OriginalRadiusSliceGlobalization
import RicciFlow.Bamler.MetricFlow.OriginalRadiusWorldlineGlobalization
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift

/-! # Clauses of `Lem_tdrrm` for the selected slab radius

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 15.16 (`Lem_tdrrm`, l.4741–4760),
assertion (e) (l.4748) and the extension claim of its proof (l.4834–4846: "`|∇ r_Rm| ≤ 1` …
`r_Rm ∘ ψ_i → r̃` locally uniformly on `ℛ*`"), for the radius `r̃` selected in
`Thm1560LimitRadiusProof.lean` (`Thm1560IsSlabWindowRadius`).

## The chart representation of `r̃`

* `convergenceChart_eventually_slice_edist_lt` — for a convergence chart `Q` and two chart points
  at chart distance `< r`, the stage slice distance is eventually `< r` (a public copy of the
  private `eventually_slice_edist_lt_of_intrinsic_lt` of `OriginalConvergenceChartSpatialRadius`).
* `thm1560_slab_chart_tendsto` — on a window `(a, 0)` of a far tail of `φ ∘ ψ` with its
  `Setting` and a convergence chart `K` along a subsequence `ns`, the slab radii at the stage
  chart points `ψ_k(b, t)` converge to `r̃(K(b, t))`: a window family converging to `K(b, t)`
  and the stage chart points converge to the same chart point, so their row distance tends to
  `0` (`tendsto_edist_of_worldline`), and `r_Rm` is `1`-Lipschitz in space with
  `|∂_t r_Rm²| ≤ C(n)`.
* `thm1560_slab_chart_le` — `r̃(K(b₁, t)) ≤ r̃(K(b₂, t)) + d_{g_t}(b₁, b₂)` for all chart points
  (`r_Rm` is `1`-Lipschitz on the row slices, and the stage distances are asymptotically at most
  the chart distance).

## Assertion (e)

* `thm1560_isIntrinsic` — the slices of `R` are length spaces (the rows are intrinsic, `R` is
  future continuous with a singleton pole slice; `limit_isIntrinsic_of_futureContinuous`).
* `thm1560SlabRadiusSliceLipschitz_of_continuous` — `Thm1560SlabRadiusSliceLipschitzStatement`
  over the continuity child `Thm1560SlabRadiusContinuousStatement` (clause (ii)): at a point of
  positive radius, `r̃ > 0` puts the point in `ℛ*` of a window (`thm1560WindowSmooth`), where the
  uniform charts of Lemma 9.23 give the chart comparison; the length-space globalization
  `ennreal_le_add_edist_of_regularCharts` handles zero values and infinity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u v uE
namespace RicciFlow.Bamler.Structure

section ChartDistance

open RicciFlow.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Stage slice distances are asymptotically at most chart distances.** For two points of a
convergence chart at chart distance `< r` at a chart time `t`, the stage slice distance of their
images at time `t` is eventually `< r` (the pulled back stage metrics converge in `C⁰` on the
image of a short path). -/
theorem convergenceChart_eventually_slice_edist_lt (Q : ConvergenceChart P C J) {t : ℝ}
    (ht : t ∈ Q.lim.times) (p q : Q.lim.Carrier) {r : ℝ}
    (hr : riemannianEDistOf (Q.lim.metric t) p q < ENNReal.ofReal r) :
    ∀ᶠ k in atTop, ∀ hk : t ∈ (Q.chart k).times,
      edist ((Q.chart k).slice ⟨t, hk⟩ (Q.toCarrier k p))
        ((Q.chart k).slice ⟨t, hk⟩ (Q.toCarrier k q)) < ENNReal.ofReal r := by
  let : Nonempty Q.lim.Carrier := ⟨p⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt (Q.lim.metric t) hr
  let ℓ := metricPathELength (Q.lim.metric t) γ 0 1
  have hfin : ℓ ≠ ⊤ := ne_top_of_lt hlen
  have hrpos : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)
  have hlr : ℓ.toReal < r := by
    simpa only [ENNReal.toReal_ofReal hrpos.le] using
      (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlen
  let L : ℝ := (r + 1) / (ℓ.toReal + 1)
  have hden : 0 < ℓ.toReal + 1 := by positivity
  have hL : 1 < L := (lt_div_iff₀ hden).mpr (by linarith)
  have hLmul : L * ℓ.toReal < r := by
    have heq : L * (ℓ.toReal + 1) = r + 1 := div_mul_cancel₀ _ hden.ne'
    nlinarith only [heq, hL]
  have hLsq : 1 < L ^ 2 := by nlinarith only [hL, sq_nonneg (L - 1)]
  let B := γ '' Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  filter_upwards [Q.metric_tendsto B hB t t (by simpa only [Icc_self] using
    (singleton_subset_iff.mpr ht)) 0 (1 - (L ^ 2)⁻¹)
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ hLsq)), Q.eventually_embedding] with k hclose hemb hk
  obtain ⟨hdiff, hclose⟩ := hclose
  let Φ := partialDiffeomorphOfInjOnOpen (Q.toCarrier k) isOpen_univ
    (hdiff.isLocalDiffeomorphOn _) hemb.2.1.injOn
  have hmap : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (Q.chart k).dim) 1
      ((Φ : Q.lim.Carrier → (Q.chart k).Carrier) ∘ γ) (Icc 0 1) :=
    (Φ.contMDiffOn_toFun.of_le (by simp)).comp hγ (fun _ _ => mem_univ _)
  have hdist := edistOf_le_metricPathELength ((Q.chart k).metric t)
    (by norm_num : (0 : ℝ) ≤ 1) hmap
  simp only [Function.comp_apply, hγ0, hγ1] at hdist
  have hlength := Perelman.KappaSolutions.metricPathELength_comp_le
    (Q.lim.metric t) ((Q.chart k).metric t) Φ (le_of_lt (lt_trans zero_lt_one hL)) hγ
    (fun _ _ => mem_univ _) (fun s hs w => by
      have hinner := (inner_comparison_of_metricDerivNormSupOn_lt hB hLsq
        (hclose t ⟨le_rfl, le_rfl⟩) (mem_image_of_mem γ ⟨hs.1.le, hs.2.le⟩) w).2
      rw [localPullMetric_inner] at hinner
      exact hinner)
  calc
    _ ≤ riemannianEDistOf ((Q.chart k).metric t) (Q.toCarrier k p) (Q.toCarrier k q) :=
      (Q.chart k).edist_slice_le_riemannianEDistOf ⟨t, hk⟩ _ _
    _ ≤ ENNReal.ofReal L * ℓ := hdist.trans hlength
    _ < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (le_of_lt (lt_trans zero_lt_one hL))]
      exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr hLmul

end ChartDistance

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The chart representation of the selected radius -/

open Classical in
/-- **The slab radii at stage chart points converge to `r̃`** (Bamler III, proof of `Lem_tdrrm`,
l.4836–4846: `r_Rm ∘ ψ_i → r̃` on `ℛ*`). On a window `(a, 0)` of a far tail `M` of `φ ∘ ψ`
with its `Setting`, let `K` be a convergence chart along a subsequence `ns`, `b` a chart point
and `t` an interior chart time. The slab radii of the stage chart points `ψ_k(b, t)` converge to
`r̃(K(b, t))`. -/
theorem thm1560_slab_chart_tendsto [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {ψ : ℕ → ℕ} {Rad : R.flow.SpaceTime → ℝ≥0∞}
    (hRad : Thm1560IsSlabWindowRadius Z φ R C ψ Rad)
    {a : ℝ} {M : ℕ} (hlt : ∀ j, (Z (φ (ψ (j + M)))).shiftStart < a)
    (hS : Setting (limitRowWindow Z (φ ∘ ψ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    (K : ConvergenceChart (fun o => limitRowWindow Z (φ ∘ ψ) R M a (o.map ns))
      ((limitRowWindowCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) M
        a).reindex (Option.map ns)) (∅ ∩ Ioo a 0))
    (b : K.lim.Carrier) {t : ℝ} (ht : t ∈ interior K.lim.times) :
    Tendsto (fun k => if h : t ∈ (K.chart k).times then
        selbrSlabRadius Z R (φ (ψ (ns k + M)))
          ((K.chart k).slice ⟨t, h⟩ (K.toCarrier k b)).val t else 0) atTop
      (𝓝 (Rad (R.flow.restrictSpaceTimeEquiv inter_subset_right
        (K.lim.toSpaceTime (b, ⟨t, interior_subset ht⟩))).val)) := by
  classical
  set zw := K.lim.toSpaceTime (b, ⟨t, interior_subset ht⟩) with hzw
  obtain ⟨Yf, hY0, hYc⟩ := selbr_exists_window_family_at hlt hS zw
  have hlimY := hRad.2 (R.flow.restrictSpaceTimeEquiv inter_subset_right zw).val a M hlt hS Yf
    (by rw [hY0]) hYc
  have hlimYs := hlimY.comp hns.tendsto_atTop
  have hext : (fun o : Option ℕ => Yf (o.map ns)) = extend
      (P := fun o : Option ℕ => limitRowWindow Z (φ ∘ ψ) R M a (o.map ns))
      zw (fun k => Yf (some (ns k))) := by
    funext o
    cases o with
    | none => exact hY0
    | some k => rfl
  have hYs := (pointConvergesWithin_congr hext _).mp (hYc.comp_strictMono hns)
  let B : ∀ k, (limitRowWindow Z (φ ∘ ψ) R M a (some (ns k))).flow.SpaceTime := fun k =>
    if h : t ∈ (K.chart k).times then (K.chart k).toSpaceTime (K.toCarrier k b, ⟨t, h⟩)
    else Yf (some (ns k))
  have hB := (K.convergesIff_self b ⟨t, interior_subset ht⟩ B).mpr
    ⟨fun _ => (b, t), by
      filter_upwards [K.eventually_embedding] with k hk
      have hBk : B k = (K.chart k).toSpaceTime (K.toCarrier k b, ⟨t, hk.1 (interior_subset ht)⟩) :=
        dite_eq_left (hk.1 (interior_subset ht))
      exact ⟨hk.1 (interior_subset ht), interior_subset ht, hBk.symm⟩, tendsto_const_nhds⟩
  have hd := tendsto_edist_of_worldline
    (P := fun o : Option ℕ => limitRowWindow Z (φ ∘ ψ) R M a (o.map ns))
    (C := (limitRowWindowCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) M
      a).reindex (Option.map ns))
    (M := fun k => (Z (φ (ψ (ns k + M)))).M)
    (fun k (z : (limitRowWindow Z (φ ∘ ψ) R M a (some (ns k))).flow.SpaceTime) =>
      (show (Z (φ (ψ (ns k + M)))).M from z.point.val))
    (fun k t => riemannianEDistOf ((Z (φ (ψ (ns k + M)))).shiftMetric t))
    (fun k t => riemannianEDistOf_comm _)
    (fun k t => riemannianEDistOf_triangle _)
    (fun k c t ht y z => rfl)
    (fun k c _ _ hab y s t => LimitRow.windowRegularChart_worldline _ a (hlt _) c
      (hS.hConcentrated (some (ns k))) hab y s t)
    K b ht (fun k => Yf (some (ns k))) B hYs hB
  have hmem : ∀ k (w : (limitRowWindow Z (φ ∘ ψ) R M a (some (ns k))).flow.SpaceTime),
      (w.time : ℝ) ∈ Icc (Z (φ (ψ (ns k + M)))).shiftStart 0 := fun k w =>
    ((limitRowWindow Z (φ ∘ ψ) R M a (some (ns k))).subset w.time.2).1
  have hgap : Tendsto (fun k => |((B k).time : ℝ) - ((Yf (some (ns k))).time : ℝ)|) atTop
      (𝓝 0) := by
    have hBt : Tendsto (fun k => ((B k).time : ℝ)) atTop (𝓝 t) := hB.1
    have hYt : Tendsto (fun k => ((Yf (some (ns k))).time : ℝ)) atTop (𝓝 t) := hYs.1
    have h := (hBt.sub hYt).abs
    rwa [sub_self, abs_zero] at h
  obtain ⟨hli, hls⟩ := curvatureRadius_liminf_limsup_eq_of_tendsto
    (fun k => (limitRowWindowNashSupportRow' Z id R 0 0
      (φ (ψ (ns k + M)))).toNashSupportRow.solution)
    (fun k => (Z (φ (ψ (ns k + M)))).shift_isRicciFlowOn.isSolutionOn_of_ordConnected
      ordConnected_Icc (Z (φ (ψ (ns k + M)))).shiftStart_lt subset_rfl)
    (fun _ => ordConnected_Icc) (fun _ => subset_rfl)
    (fun k => (show (Z (φ (ψ (ns k + M)))).M from (Yf (some (ns k))).point.val))
    (fun k => (show (Z (φ (ψ (ns k + M)))).M from (B k).point.val))
    (fun k => ((B k).time : ℝ)) (fun k => ((Yf (some (ns k))).time : ℝ))
    (Eventually.of_forall fun k => ⟨hmem k (B k), hmem k (Yf (some (ns k)))⟩) hgap hd
  have hB' : Tendsto (fun k => selbrSlabRadius Z R (φ (ψ (ns k + M))) (B k).point.val
      ((B k).time : ℝ)) atTop
      (𝓝 (Rad (R.flow.restrictSpaceTimeEquiv inter_subset_right zw).val)) :=
    tendsto_of_liminf_eq_limsup (hli.symm.trans hlimYs.liminf_eq)
      (hls.symm.trans hlimYs.limsup_eq)
  refine hB'.congr' ?_
  filter_upwards [K.eventually_embedding] with k hk
  have h := hk.1 (interior_subset ht)
  have hBk : B k = (K.chart k).toSpaceTime (K.toCarrier k b, ⟨t, h⟩) := dite_eq_left h
  rw [hBk, dite_eq_left h]
  rfl

/-- **The chart comparison for `r̃`** (Bamler III, `Lem_tdrrm`(e) in a chart): in the setting of
`thm1560_slab_chart_tendsto`, `r̃(K(b₁, t)) ≤ r̃(K(b₂, t)) + d_{g_t}(b₁, b₂)`. -/
theorem thm1560_slab_chart_le [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {ψ : ℕ → ℕ} {Rad : R.flow.SpaceTime → ℝ≥0∞}
    (hRad : Thm1560IsSlabWindowRadius Z φ R C ψ Rad)
    {a : ℝ} {M : ℕ} (hlt : ∀ j, (Z (φ (ψ (j + M)))).shiftStart < a)
    (hS : Setting (limitRowWindow Z (φ ∘ ψ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    (K : ConvergenceChart (fun o => limitRowWindow Z (φ ∘ ψ) R M a (o.map ns))
      ((limitRowWindowCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) M
        a).reindex (Option.map ns)) (∅ ∩ Ioo a 0))
    (b₁ b₂ : K.lim.Carrier) {t : ℝ} (ht : t ∈ interior K.lim.times) :
    Rad (R.flow.restrictSpaceTimeEquiv inter_subset_right
        (K.lim.toSpaceTime (b₁, ⟨t, interior_subset ht⟩))).val ≤
      Rad (R.flow.restrictSpaceTimeEquiv inter_subset_right
        (K.lim.toSpaceTime (b₂, ⟨t, interior_subset ht⟩))).val +
        riemannianEDistOf (K.lim.metric t) b₁ b₂ := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfinite
  have hd : riemannianEDistOf (K.lim.metric t) b₁ b₂ ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (ne_of_lt hfinite)).2
  set r : ℝ := (riemannianEDistOf (K.lim.metric t) b₁ b₂).toReal + ε with hr_def
  have hr : riemannianEDistOf (K.lim.metric t) b₁ b₂ < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hd]
    apply (ENNReal.ofReal_lt_ofReal_iff (show 0 < r by positivity)).mpr
    exact lt_add_of_pos_right _ hε
  have hb := convergenceChart_eventually_slice_edist_lt K (interior_subset ht) b₁ b₂ hr
  have hh := le_of_tendsto_of_tendsto (thm1560_slab_chart_tendsto hRad hlt hS hns K b₁ ht)
    ((thm1560_slab_chart_tendsto hRad hlt hS hns K b₂ ht).add
      (tendsto_const_nhds (x := ENNReal.ofReal r))) (by
      filter_upwards [hb, K.eventually_embedding] with k hk hemb
      have h := hemb.1 (interior_subset ht)
      simp only [dite_eq_left h]
      have hk' : riemannianEDistOf ((limitRowWindowNashSupportRow' Z id R 0 0
          (φ (ψ (ns k + M)))).toNashSupportRow.solution.base.metric t)
          ((K.chart k).slice ⟨t, h⟩ (K.toCarrier k b₁)).val
          ((K.chart k).slice ⟨t, h⟩ (K.toCarrier k b₂)).val < ENNReal.ofReal r := hk h
      exact (curvatureRadius_le_add_riemannianEDistOf _ _ _ t).trans
        (add_le_add le_rfl hk'.le))
  have he : ENNReal.ofReal r = riemannianEDistOf (K.lim.metric t) b₁ b₂ + ε := by
    rw [hr_def, ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg,
      ENNReal.ofReal_toReal hd, ENNReal.ofReal_coe_nnreal]
  rw [he, ← add_assoc] at hh
  exact hh

/-! ## Assertion (e) -/

/-- **The slices of the limit are length spaces** (Bamler II, journal Theorem 8.? via
`limit_isIntrinsic_of_futureContinuous`): the rows are intrinsic, `R` is future continuous and
has a singleton slice at its final time `0`. -/
theorem thm1560_isIntrinsic [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) : R.flow.IsIntrinsic := by
  obtain ⟨h0, hsub⟩ := hZ.2.2.2.2.1
  have hR : R.times = Iic 0 := hZ.2.1
  let T0 : R.times := ⟨0, h0⟩
  have : Subsingleton ((limitRowFamily Z φ R none).flow.Slice T0) := hsub
  refine limit_isIntrinsic_of_futureContinuous (P := limitRowFamily Z φ R) (C := C) (J := ∅)
    hZ.2.2.2.2.2.2.2 ordConnected_Iic
    (show R.times.OrdConnected by rw [hR]; exact ordConnected_Iic)
    (H := bamlerHn (Module.finrank ℝ E)) (fun o => ?_)
    (fun n => (Z (φ n)).slabPair_isIntrinsic.isAlmostAlwaysIntrinsic) hZ.2.2.1 T0 (fun s => ?_)
  · cases o with
    | none => exact (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
    | some k =>
      exact ((Z (φ k)).slabPair_compactnessBounds (b := fun _ => 1) subset_rfl
        zero_le_one (fun _ _ => le_rfl)).concentrated
  · exact (Set.ext_iff.mp hR (s : ℝ)).mp s.2

/-- A negative time of `R` is a left-accumulation time. -/
theorem thm1560_leftAcc {R : MetricFlowPair.{u} (Iic (0 : ℝ))} (hR : R.times = Iic 0)
    (t : R.times) : IsLeftAccumulationTime R.times t := by
  have hm : (t : ℝ) - 1 ∈ R.times := by
    have h : (t : ℝ) ≤ 0 := (Set.ext_iff.mp hR (t : ℝ)).mp t.2
    exact (Set.ext_iff.mp hR _).mpr (show (t : ℝ) - 1 ≤ 0 by linarith)
  refine isLeftAccumulationTime_of_ordConnected (by rw [hR]; exact ordConnected_Iic) t
    ⟨⟨(t : ℝ) - 1, hm⟩, ?_⟩
  exact show (t : ℝ) - 1 < t by linarith

/-- **`Thm1560SlabRadiusSliceLipschitzStatement` over the continuity child** (Bamler III,
`Lem_tdrrm`(e), l.4748, and the proof l.4836–4846). Fix `t < 0` and the window `(t - 1, 0)` of a
far tail of `φ ∘ ψ`. Its slice at `t` is the slice of `R`, a length space
(`thm1560_isIntrinsic`), on which `r̃` is continuous (clause (ii)). At a point `w` with
`r̃(w) ≠ 0`, the radii along a window family converging to `w` have positive `liminf`, so `w`
lies in `ℛ*` of the window (`thm1560WindowSmooth`); a uniform chart of Lemma 9.23 through `w`
carries the chart comparison `thm1560_slab_chart_le`. The length-space globalization
`ennreal_le_add_edist_of_regularCharts` concludes. -/
theorem thm1560SlabRadiusSliceLipschitz_of_continuous
    (hcont : Thm1560SlabRadiusContinuousStatement.{u} E) :
    Thm1560SlabRadiusSliceLipschitzStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ ψ Rad hRad t ht x y
  have hψ : StrictMono ψ := hRad.1
  have hR : R.times = Iic 0 := hZ.2.1
  obtain ⟨M, hlt, hS, -⟩ := selbr_exists_window_family hlim hZ hψ
    (z := (⟨t, x⟩ : R.flow.SpaceTime)) ht
  set a : ℝ := (t : ℝ) - 1 with ha_def
  have ha : a < 0 := by linarith
  have htw : (t : ℝ) ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    ⟨⟨ht.le, by linarith, ht⟩, t.2⟩
  let F := (limitRowWindow Z (φ ∘ ψ) R M a none).flow
  let tw : (limitRowWindow Z (φ ∘ ψ) R M a none).times := ⟨t, htw⟩
  let r : F.Slice tw → ℝ≥0∞ := fun w => Rad (⟨t, w⟩ : R.flow.SpaceTime)
  have hint : F.IsIntrinsicAt tw := thm1560_isIntrinsic hZ t
  have hrc : Continuous r :=
    (hcont Y Z hlim φ R C hZ ψ Rad hRad).comp_continuous
      (R.flow.continuous_sliceInclusion t (thm1560_leftAcc hR t)) (fun _ => ht)
  refine MetricFlow.ennreal_le_add_edist_of_regularCharts F tw (selbr_window_leftAcc hR tw)
    hint r hrc ?_ x y
  intro w hw
  obtain ⟨X, hX0, hXc⟩ := selbr_exists_window_family_at hlt hS (⟨tw, w⟩ : F.SpaceTime)
  have hXR : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val =
      (⟨t, w⟩ : R.flow.SpaceTime) := by
    rw [hX0]
    rfl
  have hT := hRad.2 _ a M hlt hS X hXR hXc
  have hpos : 0 < liminf (fun k => selbrSlabRadius Z R (φ (ψ (k + M)))
      (X (some k)).point.val ((X (some k)).time : ℝ)) atTop := by
    rw [hT.liminf_eq]
    exact pos_iff_ne_zero.mpr hw
  have hsm := thm1560WindowSmooth Y Z hlim φ R C hZ ψ hψ a ha M hlt hS X hXc hpos
  obtain ⟨W, hW, hcharts⟩ := uniformChartAt_of_export
    (P := limitRowWindow Z (φ ∘ ψ) R M a)
    (C := limitRowWindowCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) M a)
    (J := ∅ ∩ Ioo a 0) _ _ _ (lemma923_chart_uniform_bounded hS _ _ _) (X none) hsm
    (limitRowWindow_htop (X none))
  obtain ⟨ns, hns, K, hcover, hbelow⟩ := hcharts id strictMono_id
  have hm : StrictMono (id ∘ ns) := strictMono_id.comp hns
  obtain ⟨⟨p, s⟩, hps⟩ := hcover (mem_of_mem_nhds hW)
  obtain ⟨s', hs', hts⟩ := hbelow (K.lim.toSpaceTime (p, s)) ⟨(p, s), rfl⟩
  have hti := K.mem_interior_times (hS.comp_strictMono hm) p s.2 (hS.fullyDefined none hs') hts
  rw [hX0] at hps
  have hst : (s : ℝ) = t := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hps
  have htK : (t : ℝ) ∈ K.lim.times := hst ▸ s.2
  have htI : (t : ℝ) ∈ interior K.lim.times := hst ▸ hti
  refine ⟨K.lim, htK, p, (K.lim.eq_slice_of_toSpaceTime_eq (t := ⟨t, htK⟩) hps).2, ?_⟩
  intro b₁ b₂
  exact thm1560_slab_chart_le hRad hlt hS hm K b₁ b₂ htI

/-! ## Assertion (f) -/

section Worldline

open RicciFlow.Geometry

/-- **A worldline agrees with a chart line on the interior of the chart times** (survival
uniqueness; the argument of the private `worldline_eq_chart_on_interior` of
`OriginalRadiusWorldlineGlobalization`). -/
theorem thm1560_worldline_eq_chart
    {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {W : Set ℝ} (hW : W.OrdConnected) {γ : ℝ → F.regularPart}
    (hγ : (F.regularPartSpacetime hI hIn hcompat).IsWorldlineOn γ W)
    (φ : F.RegularChart) (p : φ.Carrier) {t : ℝ} (htW : t ∈ W)
    (ht : t ∈ interior φ.times)
    (hpoint : φ.toSpaceTime (p, ⟨t, interior_subset ht⟩) = (γ t).val)
    {s : ℝ} (hsW : s ∈ W) (hs : s ∈ interior φ.times) :
    (γ s).val = φ.toSpaceTime (p, ⟨s, interior_subset hs⟩) := by
  let S := F.regularPartSpacetime hI hIn hcompat
  have hOT : ∀ {r : ℝ}, r ∈ interior φ.times → r ∈ φ.openTimes :=
    fun hr => ⟨interior_subset hr,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hr)⟩
  have hbase : γ t = φ.toRegularPartChart (p, ⟨t, hOT ht⟩) :=
    Subtype.ext hpoint.symm
  have hchart := RicciFlowSpacetime.survivesTo_chart_of_mem_times
    (𝓢 := S) ⟨φ, rfl⟩ p (hOT ht) (hOT hs)
  have hcurve : S.SurvivesTo (γ t) s (γ s) := by
    refine ⟨γ, ?_, ?_, rfl⟩
    · rw [hγ.time_eq htW]
      exact hγ.mono (hW.uIcc_subset htW hsW)
    · rw [hγ.time_eq htW]
  rw [hbase] at hcurve
  exact congrArg Subtype.val (hcurve.unique hchart)

end Worldline

/-- The window times are open in the times of `R`. -/
theorem thm1560_window_isOpen {R : MetricFlowPair.{u} (Iic (0 : ℝ))} (a : ℝ) :
    IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) := by
  have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
      {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
    ext t
    exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
      fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
  rw [he]
  exact (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

/-- **The local squared-time comparison along a worldline** (Bamler III, `Lem_tdrrm`(f) near a
point of positive radius). Let `γ` be a worldline of `ℛ` on an order-connected `W` of negative
times, and `t ∈ W` with `r̃(γ t) ≠ 0`. Then `γ t` lies in `ℛ*` of the window `(t - 1, 0)`
(`thm1560WindowSmooth`); a uniform chart of Lemma 9.23 through it, lifted to `R`, carries `γ`
near `t` along its chart line (`thm1560_worldline_eq_chart`); the stage chart lines are fixed
points of the row manifolds (`LimitRow.windowRegularChart_worldline`), where
`r_Rm² (·, t) ≤ r_Rm² (·, s) + C(n)|s - t|` (`curvatureRadius_sq_le_sq_add_time`); pass to the
limit (`thm1560_slab_chart_tendsto`). -/
theorem thm1560_slab_worldline_local [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C)
    (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {ψ : ℕ → ℕ} {Rad : R.flow.SpaceTime → ℝ≥0∞}
    (hRad : Thm1560IsSlabWindowRadius Z φ R C ψ Rad)
    {W : Set ℝ} (hW : W.OrdConnected) (hWneg : W ⊆ Iio 0) {γ : ℝ → R.flow.regularPart}
    (hγ : (thm1560Spacetime R.flow hI hIn hcompat).IsWorldlineOn γ W) {t : ℝ} (htW : t ∈ W)
    (hpos : Rad (γ t).val ≠ 0) :
    ∀ᶠ s in 𝓝 t, s ∈ W → Rad (γ t).val ^ (2 : ℕ) ≤ Rad (γ s).val ^ (2 : ℕ) +
      ENNReal.ofReal (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |s - t|) := by
  have hψ : StrictMono ψ := hRad.1
  have hR : R.times = Iic 0 := hZ.2.1
  set z : R.flow.SpaceTime := (γ t).val with hz_def
  have hzt : (z.time : ℝ) = t := hγ.time_eq htW
  have ht0 : t < 0 := hWneg htW
  have hz0 : (z.time : ℝ) < 0 := hzt ▸ ht0
  obtain ⟨M, hlt, hS, -⟩ := selbr_exists_window_family hlim hZ hψ (z := z) hz0
  set a : ℝ := (z.time : ℝ) - 1 with ha_def
  have ha : a < 0 := by linarith
  have htw : (z.time : ℝ) ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    ⟨⟨hz0.le, by linarith, hz0⟩, z.time.2⟩
  let F := (limitRowWindow Z (φ ∘ ψ) R M a none).flow
  let zw : F.SpaceTime := ⟨⟨z.time, htw⟩, z.point⟩
  obtain ⟨X, hX0, hXc⟩ := selbr_exists_window_family_at hlt hS zw
  have hXR : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = z := by
    rw [hX0]
    rfl
  have hT := hRad.2 _ a M hlt hS X hXR hXc
  have hlpos : 0 < liminf (fun k => selbrSlabRadius Z R (φ (ψ (k + M)))
      (X (some k)).point.val ((X (some k)).time : ℝ)) atTop := by
    rw [hT.liminf_eq]
    exact pos_iff_ne_zero.mpr hpos
  have hsm := thm1560WindowSmooth Y Z hlim φ R C hZ ψ hψ a ha M hlt hS X hXc hlpos
  obtain ⟨Wn, hWn, hcharts⟩ := uniformChartAt_of_export
    (P := limitRowWindow Z (φ ∘ ψ) R M a)
    (C := limitRowWindowCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) M a)
    (J := ∅ ∩ Ioo a 0) _ _ _ (lemma923_chart_uniform_bounded hS _ _ _) (X none) hsm
    (limitRowWindow_htop (X none))
  obtain ⟨ns, hns, K, hcover, hbelow⟩ := hcharts id strictMono_id
  have hm : StrictMono (id ∘ ns) := strictMono_id.comp hns
  obtain ⟨⟨p, s⟩, hps⟩ := hcover (mem_of_mem_nhds hWn)
  obtain ⟨s', hs', hts⟩ := hbelow (K.lim.toSpaceTime (p, s)) ⟨(p, s), rfl⟩
  have hti := K.mem_interior_times (hS.comp_strictMono hm) p s.2 (hS.fullyDefined none hs') hts
  rw [hX0] at hps
  have hst : (s : ℝ) = t := (congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hps).trans hzt
  have htK : t ∈ K.lim.times := hst ▸ s.2
  have htI : t ∈ interior K.lim.times := hst ▸ hti
  have hs_eq : s = ⟨t, htK⟩ := Subtype.ext hst
  have hps' : K.lim.toSpaceTime (p, ⟨t, htK⟩) = zw := by
    rw [← hs_eq]
    exact hps
  -- the lifted chart
  let c : R.flow.RegularChart := K.lim.liftTimeRestrictionOfLeftAccumulation
    (hJI := inter_subset_right) (thm1560_window_isOpen a) (selbr_window_leftAcc hR)
  have hpoint : c.toSpaceTime (p, ⟨t, interior_subset htI⟩) = (γ t).val := by
    change (R.flow.restrictSpaceTimeEquiv inter_subset_right
      (K.lim.toSpaceTime (p, ⟨t, interior_subset htI⟩))).val = z
    rw [hps']
    rfl
  -- the neighbourhood
  filter_upwards [isOpen_interior.mem_nhds htI] with σ hσ hσW
  have hγσ : (γ σ).val = (R.flow.restrictSpaceTimeEquiv inter_subset_right
      (K.lim.toSpaceTime (p, ⟨σ, interior_subset hσ⟩))).val :=
    thm1560_worldline_eq_chart hI hIn hcompat hW hγ c p htW htI hpoint hσW hσ
  rw [hγσ, hz_def, ← hpoint]
  have h1 := ((ENNReal.continuous_pow 2).tendsto _).comp
    (thm1560_slab_chart_tendsto hRad hlt hS hm K p htI)
  have h2 := ((ENNReal.continuous_pow 2).tendsto _).comp
    (thm1560_slab_chart_tendsto hRad hlt hS hm K p hσ)
  refine le_of_tendsto_of_tendsto h1 (h2.add tendsto_const_nhds) ?_
  -- the row inequality
  have hlo : min σ t ∈ interior K.lim.times := by
    rcases min_choice σ t with h | h <;> rw [h] <;> assumption
  have hhi : max σ t ∈ interior K.lim.times := by
    rcases max_choice σ t with h | h <;> rw [h] <;> assumption
  have hwin : Icc (min σ t) (max σ t) ⊆ interior K.lim.times :=
    K.lim.ordConnected_times.interior.out hlo hhi
  filter_upwards [K.eventually_embedding] with k hk
  have hseg : Icc (min σ t) (max σ t) ⊆ (K.chart k).openTimes := fun w hw =>
    ⟨hk.1 (interior_subset (hwin hw)), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (mem_interior_iff_mem_nhds.mp (hwin hw)) hk.1)⟩
  have hσc : σ ∈ (K.chart k).times := hk.1 (interior_subset hσ)
  have htc : t ∈ (K.chart k).times := hk.1 (interior_subset htI)
  simp only [Function.comp_apply, dite_eq_left hσc, dite_eq_left htc]
  have hwl := LimitRow.windowRegularChart_worldline (Z (φ (ψ ((id ∘ ns) k + M)))) a (hlt _)
    (K.chart k) (hS.hConcentrated (some ((id ∘ ns) k))) hseg (K.toCarrier k p)
    ⟨t, min_le_right _ _, le_max_right _ _⟩ ⟨σ, min_le_left _ _, le_max_left _ _⟩
  have hmem : ∀ w ∈ (K.chart k).times, w ∈ Icc (Z (φ (ψ ((id ∘ ns) k + M)))).shiftStart 0 :=
    fun w hw => ((limitRowWindow Z (φ ∘ ψ) R M a (some ((id ∘ ns) k))).subset
      ((K.chart k).times_subset hw)).1
  have hrow := curvatureRadius_sq_le_sq_add_time
    (limitRowWindowNashSupportRow' Z id R 0 0
      (φ (ψ ((id ∘ ns) k + M)))).toNashSupportRow.solution
    ((Z (φ (ψ ((id ∘ ns) k + M)))).shift_isRicciFlowOn.isSolutionOn_of_ordConnected
      ordConnected_Icc (Z (φ (ψ ((id ∘ ns) k + M)))).shiftStart_lt subset_rfl)
    ordConnected_Icc subset_rfl (hmem σ hσc) (hmem t htc)
    (show (Z (φ (ψ ((id ∘ ns) k + M)))).M from
      ((K.chart k).slice ⟨σ, hσc⟩ (K.toCarrier k p)).val)
  change selbrSlabRadius Z R (φ (ψ ((id ∘ ns) k + M)))
      ((K.chart k).slice ⟨t, htc⟩ (K.toCarrier k p)).val t ^ 2 ≤ _
  have hpt : ((K.chart k).slice ⟨t, htc⟩ (K.toCarrier k p)).val =
      ((K.chart k).slice ⟨σ, hσc⟩ (K.toCarrier k p)).val := hwl
  rw [hpt]
  exact hrow

/-- **`Thm1560SlabRadiusTimeStatement` over the continuity child** (Bamler III, `Lem_tdrrm`(f),
l.4749): `Cn = 2(n² + 1)`. Along a worldline `γ` of `ℛ` on an order-connected `W ⊆ (-∞, 0)`,
`r̃ ∘ γ` is continuous (clause (ii)), the local comparison `thm1560_slab_worldline_local` holds
on the open set `{r̃ ∘ γ > 0}`, and the interval patching
`Set.OrdConnected.ennreal_sq_le_add_of_locally_le` crosses the zero set. -/
theorem thm1560SlabRadiusTime_of_continuous
    (hcont : Thm1560SlabRadiusContinuousStatement.{u} E) :
    Thm1560SlabRadiusTimeStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad
  let Cn : ℝ≥0 := ⟨2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1), by positivity⟩
  refine ⟨Cn, ?_⟩
  intro W hW hWneg γ hγ s t
  let r : W → ℝ≥0∞ := fun s => Rad (γ s).val
  have hγc : Continuous (fun t : W => (γ t).val) :=
    continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn)
  have hneg : ∀ w : W, ((γ w).val.time : ℝ) < 0 := fun w => by
    have h : ((γ w).val.time : ℝ) = (w : ℝ) := hγ.time_eq w.2
    rw [h]
    exact hWneg w.2
  have hr : Continuous r :=
    (hcont Y Z hlim φ R C hZ ψ Rad hRad).comp_continuous hγc hneg
  have hO : IsOpen {w : W | 0 < r w} := isOpen_lt continuous_const hr
  refine hW.ennreal_sq_le_add_of_locally_le hr hO
    (fun w hw => nonpos_iff_eq_zero.mp (not_lt.mp hw)) ?_ s t
  intro w hw
  apply eventually_nhdsWithin_of_eventually_nhds
  have hloc := thm1560_slab_worldline_local hlim hZ hI hIn hcompat hRad hW hWneg hγ w.2
    (ne_of_gt hw)
  filter_upwards [(continuous_subtype_val.tendsto w).eventually hloc] with v hv
  have h := hv v.2
  have he : ENNReal.ofReal (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |(v : ℝ) - w|) =
      (Cn : ℝ≥0∞) * edist w v := by
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq, abs_sub_comm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    rfl
  rw [he] at h
  exact h

/-! ## Continuity -/

/-- **Continuity of an `[0, ∞]`-valued function from two-sided closeness.** -/
theorem ennreal_continuousAt_of_forall_close {X : Type*} [TopologicalSpace X]
    {f : X → ℝ≥0∞} {x : X}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ y in 𝓝 x, f x ≤ f y + ε ∧ f y ≤ f x + ε) :
    ContinuousAt f x := by
  by_cases htop : f x = ⊤
  · unfold ContinuousAt
    rw [htop]
    refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun n => ?_
    filter_upwards [h 1 one_pos] with y hy
    have hy' : f y = ⊤ := by
      by_contra hne
      have h1 := hy.1
      rw [htop, top_le_iff] at h1
      exact ENNReal.add_ne_top.mpr ⟨hne, ENNReal.one_ne_top⟩ h1
    rw [hy']
    exact ENNReal.coe_lt_top
  · unfold ContinuousAt
    rw [ENNReal.tendsto_nhds htop]
    intro ε hε
    filter_upwards [h ε hε] with y hy
    exact ⟨tsub_le_iff_right.mpr hy.1, hy.2⟩

/-- **Continuity of `r̃` at a point of positive radius** (Bamler III, `Lem_tdrrm`, l.4743, via the
proof l.4836–4846): such a point lies in `ℛ*` of a window (`thm1560WindowSmooth`), where the
radius modulus `thm1560WindowModulus` bounds the radii along every family converging near it
within `ε` of those along a family converging to it; `r̃` is the limit along both. -/
theorem thm1560_slab_continuousAt_of_ne_zero [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C)
    {ψ : ℕ → ℕ} {Rad : R.flow.SpaceTime → ℝ≥0∞}
    (hRad : Thm1560IsSlabWindowRadius Z φ R C ψ Rad)
    {z : R.flow.SpaceTime} (hz : (z.time : ℝ) < 0) (hpos : Rad z ≠ 0) :
    ContinuousAt Rad z := by
  have hψ : StrictMono ψ := hRad.1
  have hR : R.times = Iic 0 := hZ.2.1
  obtain ⟨M, hlt, hS, X, hXR, hXc⟩ := selbr_exists_window_family hlim hZ hψ hz
  have ha : (z.time : ℝ) - 1 < 0 := by linarith
  have hT := hRad.2 _ _ M hlt hS X hXR hXc
  have hlpos : 0 < liminf (fun k => selbrSlabRadius Z R (φ (ψ (k + M)))
      (X (some k)).point.val ((X (some k)).time : ℝ)) atTop := by
    rw [hT.liminf_eq]
    exact pos_iff_ne_zero.mpr hpos
  have hsm := thm1560WindowSmooth Y Z hlim φ R C hZ ψ hψ _ ha M hlt hS X hXc hlpos
  apply ennreal_continuousAt_of_forall_close
  intro ε hε
  obtain ⟨U, hU, hUb⟩ := thm1560WindowModulus Y Z hlim φ R C hZ ψ hψ _ ha M hlt hS X hXc hsm ε hε
  have hV := selbr_window_image_mem_nhds hR (Z := Z) (φ := φ ∘ ψ) (M := M)
    (a := (z.time : ℝ) - 1) hU
  rw [hXR] at hV
  filter_upwards [hV] with z' hz'
  obtain ⟨w, hw, rfl⟩ := hz'
  obtain ⟨X', hX'0, hX'c⟩ := selbr_exists_window_family_at hlt hS w
  have hX'R : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X' none)).val =
      (R.flow.restrictSpaceTimeEquiv inter_subset_right w).val := by
    rw [hX'0]
  have hT' := hRad.2 _ _ M hlt hS X' hX'R hX'c
  have hev := hUb X' (by rw [hX'0]; exact hw) hX'c
  exact ⟨le_of_tendsto_of_tendsto hT (hT'.add tendsto_const_nhds) (hev.mono fun k hk => hk.1),
    le_of_tendsto_of_tendsto hT' (hT.add tendsto_const_nhds) (hev.mono fun k hk => hk.2)⟩

variable (E) in
/-- **Child: `r̃` is small near its zeros** (Bamler III, `Lem_tdrrm`, l.4743, with (b), (g)).

*Why true.* If `r̃(z_j) > ε` along `z_j → z` with `t(z) < 0`, then by (g) (Bamler II, Theorem
9.24, `SYNConvParabNbhd`) the unscathed parabolic neighbourhoods `P°(z_j; ε/2)` lie in `ℛ*` and
contain `z` for large `j`, so `z ∈ ℛ*`, where the radius modulus gives `r̃(z) ≥ ε`; hence
`r̃(z) = 0` forces `r̃ → 0` at `z`. -/
def Thm1560SlabRadiusZeroContinuityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ z : R.flow.SpaceTime, (z.time : ℝ) < 0 → Rad z = 0 → Tendsto Rad (𝓝 z) (𝓝 0)

/-- **`Thm1560SlabRadiusContinuousStatement` over the zero child**: at a point of positive
radius `thm1560_slab_continuousAt_of_ne_zero`, at a zero `Thm1560SlabRadiusZeroContinuityStatement`.
-/
theorem thm1560SlabRadiusContinuous_of_zero
    (hzero : Thm1560SlabRadiusZeroContinuityStatement.{u} E) :
    Thm1560SlabRadiusContinuousStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ ψ Rad hRad z hz
  apply ContinuousAt.continuousWithinAt
  by_cases h0 : Rad z = 0
  · unfold ContinuousAt
    rw [h0]
    exact hzero Y Z hlim φ R C hZ ψ Rad hRad z hz h0
  · exact thm1560_slab_continuousAt_of_ne_zero hlim hZ hRad hz h0

/-! ## Assertion (c) -/

/-- **A window family of `φ` read along `ψ`** (as `selbr_window_reindex`, from the base
correspondence `C`). If `ψ (k + M') = g k + M` with `g` strictly increasing, a window family `X`
of `(φ, M)` on `(a, 0)`, read along `g`, is a window family of `(φ ∘ ψ, M')` on `(a, 0)` with
the same limit point, converging within the window correspondence of `C` reindexed along `ψ`,
with the same slab radii. -/
theorem thm1560_window_family_subseq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) {ψ : ℕ → ℕ} {M M' : ℕ} {a : ℝ} {g : ℕ → ℕ} (hg : StrictMono g)
    (hidx : ∀ k, ψ (k + M') = g k + M)
    (X : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0)) :
    ∃ X' : ∀ o, (limitRowWindow Z (φ ∘ ψ) R M' a o).flow.SpaceTime,
      X' none = X none ∧
      (limitRowWindowCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ)
        M' a).PointConvergesWithin (fun o => (X' o).time) (fun o => (X' o).point)
          (∅ ∩ Ioo a 0) ∧
      ∀ k, selbrSlabRadius Z R (φ (ψ (k + M'))) (X' (some k)).point.val
          ((X' (some k)).time : ℝ) =
        selbrSlabRadius Z R (φ (g k + M)) (X (some (g k))).point.val
          ((X (some (g k))).time : ℝ) := by
  let Q : ℕ → Type u := fun i =>
    (((Z i).slabPair).restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime
  let X' : ∀ o, (limitRowWindow Z (φ ∘ ψ) R M' a o).flow.SpaceTime :=
    fun o => match o with
    | none => X none
    | some k => cast (congrArg (fun j => Q (φ j)) (hidx k).symm) (X (some (g k)))
  let G : Option ℕ → Option ℕ := fun o => Option.map (· + M) (Option.map g o)
  let Xb : ∀ o, ((limitRowFamily Z φ R (G o)).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow.SpaceTime := fun o =>
    match o with
    | none => X none
    | some k => X (some (g k))
  have h1 := hconv.comp_strictMono hg
  have hXb : (fun o : Option ℕ => X (o.map g)) = Xb := by
    funext o
    cases o <;> rfl
  have h2 := (pointConvergesWithin_congr hXb _).mp h1
  have hG : (fun o => Option.map ψ (Option.map (· + M') o)) = G := by
    funext o
    cases o with
    | none => rfl
    | some k => exact congrArg some (hidx k)
  have hX' : HEq X' Xb := by
    refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o with
    | none => rfl
    | some k => exact cast_heq _ _
  have h3 := selbr_window_transport_symm (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map ψ) (Option.map (· + M')) G hG
    (thm1528_subseq_domains_eq Z φ ψ) (thm1528_subseq_family_heq Z φ ψ R)
    (thm1528SubseqCorrespondence_heq Z φ R C ψ) hX' h2
  have hcast : ∀ (j j' : ℕ) (e : j' = j) (x : Q (φ j')),
      selbrSlabRadius Z R (φ j) (cast (congrArg (fun j => Q (φ j)) e) x).point.val
          ((cast (congrArg (fun j => Q (φ j)) e) x).time : ℝ) =
        selbrSlabRadius Z R (φ j') x.point.val (x.time : ℝ) := by
    rintro j j' rfl x
    rfl
  exact ⟨X', rfl, h3, fun k => hcast _ _ (hidx k).symm (X (some (g k)))⟩

variable (E) in
/-- **Child: a slab radius floor at points of `ℛ*` of a window** (Bamler III, `Cl_rrm_RRstar_conv`
(a), converse; the window form of Lane C's `exists_tdrrmConverges_liminf_rowRadius_pos`). At a
point of `ℛ*` of a window `(a, 0)` of a tail of `φ` with its `Setting`, some window family
converging to it has slab radii eventually `≥ r > 0`.

*Why true.* Take the Definition 9.20 witness: points `x_k → x` with `|Rm| ≤ ρ⁻²` on the
unscathed `P(x_k; ρ)` in the regular part of the window rows. The window rows are smooth Ricci
flows with full regular part, so for `r = min(ρ, √((t(x) - a)/2), √(-t(x)/2))` and large `k`
the parabolic cylinder `B(x_k, r) × [t_k - r², t_k + r²]` lies in `P(x_k; ρ)` and in the window,
and `r` is admissible for the slab curvature radius at `x_k`. -/
def Thm1560WindowStarSlabFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (a : ℝ) (M : ℕ), (∀ k, (Z (φ (k + M))).shiftStart < a) →
        ∀ hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)),
        ∀ hIn' : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial,
        ∀ x : (limitRowWindow Z φ R M a none).flow.SpaceTime,
          x ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
            hS.ordConnected_times hIn' hS.regularPartsCompatible' →
          ∃ (X : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime) (r : ℝ), 0 < r ∧
            X none = x ∧
            (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
              (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) ∧
            ∀ᶠ k in atTop, ENNReal.ofReal r ≤
              selbrSlabRadius Z R (φ (k + M)) (X (some k)).point.val ((X (some k)).time : ℝ)

/-- **`Thm1560SlabRadiusPosStatement` over the floor child** (Bamler III, `Lem_tdrrm`(c),
l.4746): the floor child gives a family of `(φ, M)` converging to the point with slab radii
`≥ r > 0`; read along `ψ` on a far tail `M'` of `φ ∘ ψ` with its `Setting`
(`thm1560_window_family_subseq`), it converges within the window correspondence of `φ ∘ ψ`, so
its radii tend to `r̃` (`Thm1560IsSlabWindowRadius`), and `r̃ ≥ r`. -/
theorem thm1560SlabRadiusPos_of_floor (hfloor : Thm1560WindowStarSlabFloorStatement.{u} E) :
    Thm1560SlabRadiusPosStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ ψ Rad hRad a M hlt hS hIn' s hs hsw y hx
  have hψ : StrictMono ψ := hRad.1
  obtain ⟨X, r, hr, hX0, hXc, hXr⟩ := hfloor Y Z hlim φ R C hZ a M hlt hS hIn' _ hx
  obtain ⟨N, hN⟩ :=
    IsLimitRowSlabLimit.exists_setting_restrict hlim (isLimitRowSlabLimit_subseq hZ hψ) a
  obtain ⟨hlt', hS'⟩ := hN (max N M) (le_max_left _ _)
  have hge : ∀ k, M ≤ ψ (k + max N M) := fun k =>
    (le_max_right N M).trans ((Nat.le_add_left _ _).trans (hψ.id_le _))
  let g : ℕ → ℕ := fun k => ψ (k + max N M) - M
  have hg : StrictMono g := fun i j hij => by
    have h1 := hψ (Nat.add_lt_add_right hij (max N M))
    have h2 := hge i
    have h3 := hge j
    simp only [g]
    omega
  have hidx : ∀ k, ψ (k + max N M) = g k + M := fun k => by
    have h := hge k
    simp only [g]
    omega
  obtain ⟨X', hX'0, hX'c, hX'r⟩ := thm1560_window_family_subseq C hg hidx X hXc
  have hXR : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X' none)).val =
      (⟨⟨s, hs⟩, y⟩ : R.flow.SpaceTime) := by
    rw [hX'0, hX0]
    rfl
  have hT := hRad.2 _ a (max N M) hlt' hS' X' hXR hX'c
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal r ≤ selbrSlabRadius Z R (φ (ψ (k + max N M)))
      (X' (some k)).point.val ((X' (some k)).time : ℝ) := by
    filter_upwards [hg.tendsto_atTop.eventually hXr] with k hk
    rw [hX'r k]
    exact hk
  exact (ENNReal.ofReal_pos.mpr hr).trans_le (ge_of_tendsto hT hev)

end RicciFlow.Bamler.Structure
