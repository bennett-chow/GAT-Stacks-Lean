/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528WindowFamilyExtensionProof
import RicciFlow.Bamler.Structure.Thm1528WindowStarCompareProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmRadiusModulus

/-! # The spatial modulus of `Lem_tdrrm` on limit-row windows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4836–4846 (the
uniform charts of Lemma 9.23, the `2`-Lipschitz maps `ψ_k`, worldlines). Lane C's proved
`tdrrm_spatial_modulus` (`NoncollapsedRFLimitTdrrmRadiusModulus.lean`), ported to the window rows
of `Thm1528SelectionBridge.lean`.

`NoncollapsedRFLimit` has rows over `𝓡 n` in universe `0` on the times `(-T_∞, 0)`, while the
window rows are `LimitRow.{u} E Y` over a general model `E` on `(a, 0)`, so Lane C's lemma cannot
be instantiated; its proof is repeated with three window replacements:

* the worldlines of row charts are `LimitRow.windowRegularChart_worldline`;
* the slice distance of a window row at time `s` is, by definition, the Riemannian distance of
  the translated metric `shiftMetric s` (`limitRow_window_slice_edist`), and
  `shiftMetric s = g_{Tᵢ + s}` (`LimitRow.shiftMetric_apply`);
* the families are indexed by the window family itself (no extra `κ`).

## Headlines

* `selbr_window_spatial_modulus_gen` — the spatial modulus on one window, in `shiftMetric`;
* `thm1528WindowSpatialModulus` — `Thm1528WindowSpatialModulusStatement`, proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal NNReal Topology Manifold
universe u v uE
namespace RicciFlow.Bamler.Structure

section PairDistance

open RicciFlow.Geometry DifferentialGeometry.CheegerGromovCompactness

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- Near an interior chart point, stage slices of nearby chart points are eventually close
(Lane C's private `chart_spatial_proximity''`). -/
theorem convergenceChart_spatial_proximity (K : ConvergenceChart P C J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior K.lim.times)
    (p : K.lim.Carrier) {q : ℕ → K.lim.Carrier} {t : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 p)) (ht : Tendsto t atTop (𝓝 t₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ hk : t k ∈ (K.chart k).times,
      edist ((K.chart k).slice ⟨t k, hk⟩ (K.toCarrier k p))
        ((K.chart k).slice ⟨t k, hk⟩ (K.toCarrier k (q k))) < ENNReal.ofReal ε := by
  obtain ⟨R, hR, _, δ, hδ, _, hb⟩ := K.exists_local_eventually_edist_le ht₀ p
  have htime : ∀ᶠ k in atTop, t k ∈ Icc (t₀ - δ) (t₀ + δ) :=
    ht.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hqR := hq.eventually (RicciFlow.Geometry.eventually_riemannianEDistOf_lt (K.lim.metric t₀) p
    (ENNReal.ofReal_pos.mpr hR))
  have hqε := hq.eventually (RicciFlow.Geometry.eventually_riemannianEDistOf_lt (K.lim.metric t₀) p
    (ENNReal.ofReal_pos.mpr (half_pos hε)))
  filter_upwards [hb, htime, hqR, hqε] with k hbk htk hRk hεk hk
  obtain ⟨hw, hh⟩ := hbk
  calc
    _ ≤ ENNReal.ofReal 2 * riemannianEDistOf (K.lim.metric t₀) p (q k) :=
      hh ⟨t k, htk⟩ (q k) hRk
    _ < ENNReal.ofReal 2 * ENNReal.ofReal (ε / 2) := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left
        (by norm_num : ENNReal.ofReal (2 : ℝ) ≠ 0) ENNReal.ofReal_ne_top hεk
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

end PairDistance

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The slice distance of a window row** is the Riemannian distance of the translated metric
`shiftMetric s` (by definition of the slab pair, `metricFlowOfRicciFlowOn` of the translated
row). -/
theorem limitRow_window_slice_edist [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ)
    (a : ℝ) (k : ℕ) (c : (limitRowWindow Z φ R M a (some k)).flow.RegularChart) (t : ℝ)
    (ht : t ∈ c.times) (y z : c.Carrier) :
    edist (c.slice ⟨t, ht⟩ y) (c.slice ⟨t, ht⟩ z) =
      riemannianEDistOf ((Z (φ (k + M))).shiftMetric t)
        (show (Z (φ (k + M))).M from (c.toSpaceTime (y, ⟨t, ht⟩)).point.val)
        (show (Z (φ (k + M))).M from (c.toSpaceTime (z, ⟨t, ht⟩)).point.val) :=
  rfl

/-- **The spatial modulus on one window** (l.4836–4846; Lane C's `tdrrm_spatial_modulus`). On a
window `(a, 0)` of a tail `M` with its `Setting`, let `X` converge to a point of `ℛ*`. For
`δ > 0` there is a neighbourhood `U` of the limit such that for every window family `X'`
converging to a point of `U`, eventually the distance of the row points of `X` and `X'` in
`shiftMetric (t(X_k))` is `< δ`. -/
theorem selbr_window_spatial_modulus_gen [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {a : ℝ} {M : ℕ} (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (X : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0))
    (hx : X none ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
      hS.ordConnected_times hIn hS.regularPartsCompatible')
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 (X none), ∀ X' : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime, X' none ∈ U →
      (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
        (fun o => (X' o).time) (fun o => (X' o).point) (∅ ∩ Ioo a 0) →
      ∀ᶠ k in atTop, riemannianEDistOf ((Z (φ (k + M))).shiftMetric ((X (some k)).time : ℝ))
        ((X (some k)).point.val : (Z (φ (k + M))).M)
        ((X' (some k)).point.val : (Z (φ (k + M))).M) < ENNReal.ofReal δ := by
  classical
  obtain ⟨W, hW, hcharts⟩ := uniformChartAt_of_export
    (P := limitRowWindow Z φ R M a) (C := limitRowWindowCorrespondence Z φ R C M a)
    (J := ∅ ∩ Ioo a 0) _ _ _ (lemma923_chart_uniform_bounded hS _ _ _) (X none) hx
    (limitRowWindow_htop (X none))
  have hTI : (limitRowWindow Z φ R M a none).flow.TransitionsTimeIndependent :=
    MetricFlow.transitionsTimeIndependent_of_isHConcentrated
      RicciFlow.Analysis.Heat.localInitialRegularity (hS.hConcentrated none)
  have hext : ∀ (Xs : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime) (κ : ℕ → ℕ),
      (fun o : Option ℕ => Xs (o.map κ)) = extend
        (P := fun o : Option ℕ => limitRowWindow Z φ R M a (o.map κ))
        (Xs none) (fun k => Xs (some (κ k))) := by
    intro Xs κ
    funext o
    cases o <;> rfl
  -- the reference chart `K₀` and the neighbourhood `U`
  obtain ⟨ns₀, hns₀, K₀, hcover₀, hbelow₀⟩ := hcharts id strictMono_id
  obtain ⟨⟨p₀, ⟨t₀, ht₀K⟩⟩, hpt₀⟩ := hcover₀ (mem_of_mem_nhds hW)
  have hint₀ : t₀ ∈ interior K₀.lim.times := by
    obtain ⟨s, hs, hts⟩ := hbelow₀ (K₀.lim.toSpaceTime (p₀, ⟨t₀, ht₀K⟩)) ⟨_, rfl⟩
    exact K₀.mem_interior_times (hS.comp_strictMono (strictMono_id.comp hns₀)) p₀ ht₀K
      (hS.fullyDefined none hs) hts
  obtain ⟨ε₁, hε₁, hε₁sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint₀)
  have hWx : W ∈ 𝓝 (K₀.lim.toSpaceTime (p₀, ⟨t₀, ht₀K⟩)) := by rw [hpt₀]; exact hW
  have hpre : K₀.lim.toSpaceTime ⁻¹' W ∈ 𝓝 (p₀, (⟨t₀, ht₀K⟩ : K₀.lim.times)) :=
    K₀.lim.isOpenEmbedding_toSpaceTime.continuous.continuousAt.preimage_mem_nhds hWx
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨r₀, hr₀, hr₀u⟩ :=
    Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds
      (K₀.lim.metric t₀) p₀ hu
  obtain ⟨εv, hεv, hεvsub⟩ := Metric.mem_nhds_iff.mp hv
  set r : ℝ := min r₀ (δ / 8) with hr_def
  have hr : 0 < r := lt_min hr₀ (by positivity)
  set δ' : ℝ := min (min εv (ε₁ / 2)) δ with hδ'_def
  have hδ' : 0 < δ' := lt_min (lt_min hεv (half_pos hε₁)) hδ
  have hbox : ∀ (b : K₀.lim.Carrier) (s : K₀.lim.times),
      riemannianEDistOf (K₀.lim.metric t₀) p₀ b < ENNReal.ofReal r → |(s : ℝ) - t₀| < εv →
      K₀.lim.toSpaceTime (b, s) ∈ W := by
    intro b s hb hs
    apply huv
    refine ⟨hr₀u (hb.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))).le, hεvsub ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hs
  have hopen₀ : ∀ s : ℝ, |s - t₀| < ε₁ / 2 → s ∈ K₀.lim.openTimes := by
    intro s hs
    apply mem_openTimes_of_mem_interior
    apply hε₁sub
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  refine ⟨K₀.lim.toSpaceTime '' ({b | riemannianEDistOf (K₀.lim.metric t₀) p₀ b <
    ENNReal.ofReal r} ×ˢ {s : K₀.lim.times | |(s : ℝ) - t₀| < δ'}), ?_, ?_⟩
  · rw [← hpt₀]
    refine K₀.lim.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds (prod_mem_nhds
      (RicciFlow.Geometry.eventually_riemannianEDistOf_lt _ p₀ (ENNReal.ofReal_pos.mpr hr)) ?_)
    exact (isOpen_lt (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
      continuous_const).mem_nhds (by simpa using hδ')
  rintro X' ⟨⟨p', s'⟩, ⟨hp', hs'⟩, hq'⟩ hc'
  have hs'δ : |(s' : ℝ) - t₀| < δ' := hs'
  have hseg : ∀ s ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀), |s - t₀| ≤ |(s' : ℝ) - t₀| := by
    intro s hs
    have h3 := neg_abs_le ((s' : ℝ) - t₀)
    have h4 := le_abs_self ((s' : ℝ) - t₀)
    rcases le_total (s' : ℝ) t₀ with h | h
    · rw [min_eq_left h, max_eq_right h] at hs
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · rw [min_eq_right h, max_eq_left h] at hs
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
  have hφwin : Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) ⊆ K₀.lim.openTimes := fun s hs =>
    hopen₀ s ((hseg s hs).trans_lt (hs'δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  have hWseg : ∀ s (hs : s ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀)),
      K₀.lim.toSpaceTime (p', ⟨s, (hφwin hs).1⟩) ∈ W := fun s hs =>
    hbox p' _ hp' ((hseg s hs).trans_lt (hs'δ.trans_le ((min_le_left _ _).trans
      (min_le_left _ _))))
  apply eventually_of_forall_subseq
  intro σ hσ
  obtain ⟨ns, hns, K, hWK, hbelowK⟩ := hcharts σ hσ
  have hm : StrictMono (σ ∘ ns) := hσ.comp hns
  refine ⟨ns, hns, ?_⟩
  have hintK : ∀ z : K.lim.Carrier × K.lim.times, (z.2 : ℝ) ∈ interior K.lim.times := by
    intro z
    obtain ⟨s, hs, hts⟩ := hbelowK (K.lim.toSpaceTime z) ⟨z, rfl⟩
    exact K.mem_interior_times (hS.comp_strictMono hm) z.1 z.2.2 (hS.fullyDefined none hs) hts
  have hintKW : ∀ w ∈ W, (w.time : ℝ) ∈ interior K.lim.times := by
    intro w hw
    obtain ⟨z, hz⟩ := hWK hw
    rw [← hz]
    exact hintK z
  obtain ⟨⟨p, ⟨tx, htxK⟩⟩, hpx⟩ := hWK (mem_of_mem_nhds hW)
  have htx : tx = t₀ :=
    (congrArg (fun z : (limitRowWindow Z φ R M a none).flow.SpaceTime => (z.time : ℝ))
      (hpx.trans hpt₀.symm))
  subst tx
  have hintKt₀ : t₀ ∈ interior K.lim.times := hintK (p, ⟨t₀, htxK⟩)
  have hψwin : Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) ⊆ K.lim.openTimes := fun s hs =>
    mem_openTimes_of_mem_interior _ (hintKW _ (hWseg s hs))
  have hseg_s' : (s' : ℝ) ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have hseg_t₀ : t₀ ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨b, hb⟩ := exists_worldline_of_transitionsTimeIndependent hTI K₀.lim K.lim p'
    min_le_max hφwin hψwin fun s hs => hWK (hWseg s hs)
  have hq : K₀.lim.toSpaceTime (p', s') = K.lim.toSpaceTime (b, ⟨s', (hψwin hseg_s').1⟩) :=
    hb s' hseg_s'
  have hbt₀ : K₀.lim.toSpaceTime (p', ⟨t₀, ht₀K⟩) = K.lim.toSpaceTime (b, ⟨t₀, htxK⟩) :=
    hb t₀ hseg_t₀
  -- the converging families in the chart `K`
  have hyκ := (pointConvergesWithin_congr (hext X (σ ∘ ns)) _).mp (hconv.comp_strictMono hm)
  have hzκ := (pointConvergesWithin_congr (hext X' (σ ∘ ns)) _).mp (hc'.comp_strictMono hm)
  rw [← hpx] at hyκ
  rw [← hq', hq] at hzκ
  obtain ⟨qy, hey, hqy⟩ := (K.convergesIff_self p ⟨t₀, htxK⟩ _).mp hyκ
  obtain ⟨qz, hez, hqz⟩ := (K.convergesIff_self b ⟨s', (hψwin hseg_s').1⟩ _).mp hzκ
  set τ : ℕ → ℝ := fun k => (qy k).2 with hτ_def
  have hτ : Tendsto τ atTop (𝓝 t₀) := (continuous_snd.tendsto (p, t₀)).comp hqy
  -- the path in `K₀` and its points in `K`
  obtain ⟨γ, hγ0, hγ1, hγs, hγl⟩ := exists_lt_of_edistOf_lt (K₀.lim.metric t₀) hp'
  have hstay : ∀ s ∈ Icc (0 : ℝ) 1,
      riemannianEDistOf (K₀.lim.metric t₀) p₀ (γ s) < ENNReal.ofReal r := by
    intro s hs
    have h := edistOf_le_metricPathELength (K₀.lim.metric t₀) hs.1
      (hγs.mono (Icc_subset_Icc le_rfl hs.2))
    rw [hγ0] at h
    exact (h.trans (metricPathELength_mono _ γ le_rfl hs.2)).trans_lt hγl
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hcl : ∀ s, cl s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl_eq : ∀ s ∈ Icc (0 : ℝ) 1, cl s = s := fun s hs => by
    simp only [cl, min_eq_right hs.2, max_eq_right hs.1]
  let gg : ℝ → K₀.lim.Carrier := fun s => γ (cl s)
  have hggc : Continuous gg :=
    hγs.continuousOn.comp_continuous (by fun_prop) hcl
  have hspec : ∀ s : ℝ, ∃ c : K.lim.Carrier,
      K.lim.toSpaceTime (c, ⟨t₀, htxK⟩) = K₀.lim.toSpaceTime (gg s, ⟨t₀, ht₀K⟩) := by
    intro s
    obtain ⟨⟨c, t⟩, hct⟩ := hWK (hbox (gg s) ⟨t₀, ht₀K⟩ (hstay _ (hcl s)) (by simpa using hεv))
    have ht : t = ⟨t₀, htxK⟩ :=
      Subtype.ext (congrArg (fun z : (limitRowWindow Z φ R M a none).flow.SpaceTime =>
        (z.time : ℝ)) hct)
    exact ⟨c, ht ▸ hct⟩
  choose lf hlf using hspec
  have hlfcont : Continuous lf := by
    have h1 : Continuous (fun s => (lf s, (⟨t₀, htxK⟩ : K.lim.times))) := by
      rw [K.lim.isOpenEmbedding_toSpaceTime.isInducing.continuous_iff]
      have : (K.lim.toSpaceTime ∘ fun s => (lf s, (⟨t₀, htxK⟩ : K.lim.times))) =
          fun s => K₀.lim.toSpaceTime (gg s, ⟨t₀, ht₀K⟩) := funext hlf
      rw [this]
      exact K₀.lim.isOpenEmbedding_toSpaceTime.continuous.comp (hggc.prodMk continuous_const)
    exact continuous_fst.comp h1
  have hgg0 : gg 0 = p₀ := by
    rw [show gg 0 = γ 0 from congrArg γ (hcl_eq 0 ⟨le_rfl, zero_le_one⟩), hγ0]
  have hgg1 : gg 1 = p' := by
    rw [show gg 1 = γ 1 from congrArg γ (hcl_eq 1 ⟨zero_le_one, le_rfl⟩), hγ1]
  have hlf0 : lf 0 = p := by
    have h : K.lim.toSpaceTime (lf 0, ⟨t₀, htxK⟩) = K.lim.toSpaceTime (p, ⟨t₀, htxK⟩) :=
      (hlf 0).trans (by rw [hgg0]; exact hpt₀.trans hpx.symm)
    exact congrArg Prod.fst (K.lim.injective_toSpaceTime h)
  have hlf1 : lf 1 = b := by
    have h : K.lim.toSpaceTime (lf 1, ⟨t₀, htxK⟩) = K.lim.toSpaceTime (b, ⟨t₀, htxK⟩) :=
      (hlf 1).trans (by rw [hgg1]; exact hbt₀)
    exact congrArg Prod.fst (K.lim.injective_toSpaceTime h)
  -- the chain estimate at time `t₀`
  let i : ℕ → ℕ := fun k => (σ ∘ ns) k
  let D : ℕ → ℝ → ℝ → ℝ≥0∞ := fun k s₁ s₂ =>
    if h : t₀ ∈ (K.chart k).times then
      riemannianEDistOf ((Z (φ (i k + M))).shiftMetric (τ k))
        (((K.chart k).toSpaceTime (K.toCarrier k (lf s₁), ⟨t₀, h⟩)).point.val :
          (Z (φ (i k + M))).M)
        (((K.chart k).toSpaceTime (K.toCarrier k (lf s₂), ⟨t₀, h⟩)).point.val :
          (Z (φ (i k + M))).M)
    else 0
  have hDdef : ∀ k s₁ s₂ (h : t₀ ∈ (K.chart k).times), D k s₁ s₂ =
      riemannianEDistOf ((Z (φ (i k + M))).shiftMetric (τ k))
        (((K.chart k).toSpaceTime (K.toCarrier k (lf s₁), ⟨t₀, h⟩)).point.val :
          (Z (φ (i k + M))).M)
        (((K.chart k).toSpaceTime (K.toCarrier k (lf s₂), ⟨t₀, h⟩)).point.val :
          (Z (φ (i k + M))).M) :=
    fun k s₁ s₂ h => by simp only [D, h, ↓reduceDIte]
  -- the worldlines of the row charts
  have hwl : ∀ k {c d : ℝ} (hw : Icc c d ⊆ (K.chart k).openTimes) (y : (K.chart k).Carrier)
      (s t : Icc c d),
      (((K.chart k).toSpaceTime (y, ⟨s, (hw s.2).1⟩)).point.val : (Z (φ (i k + M))).M) =
        (((K.chart k).toSpaceTime (y, ⟨t, (hw t.2).1⟩)).point.val : (Z (φ (i k + M))).M) :=
    fun k _ _ hw y s t => LimitRow.windowRegularChart_worldline (Z (φ (i k + M))) a (hlt _)
      (K.chart k) (hS.hConcentrated (some (i k))) hw y s t
  let ℓ : ℝ → ℝ → ℝ≥0∞ := fun s₁ s₂ =>
    metricPathELength (I := 𝓡 K₀.lim.dim) (K₀.lim.metric t₀) γ s₁ s₂
  have hchain : ∀ᶠ k in atTop, D k 0 1 ≤ 2 * ℓ 0 1 := by
    refine eventually_le_of_local_chain (fun k a₁ a₂ a₃ => ?_)
      (fun a₁ a₂ a₃ _ h₁ h₂ _ => metricPathELength_add' _ γ h₁ h₂) ?_
    · by_cases h : t₀ ∈ (K.chart k).times
      · rw [hDdef k a₁ a₃ h, hDdef k a₁ a₂ h, hDdef k a₂ a₃ h]
        exact riemannianEDistOf_triangle _ _ _ _
      · simp [D, h]
    intro s hs
    obtain ⟨rc, hrc, δc, hδc, hwinc, hevc⟩ := exists_local_eventually_edist_le_pair K hintKt₀
      (lf s)
    obtain ⟨UK, hUK, hisoK⟩ := K.lim.localIsometry ⟨t₀, htxK⟩ (lf s)
    obtain ⟨U₀, hU₀, hiso₀⟩ := K₀.lim.localIsometry ⟨t₀, ht₀K⟩ (gg s)
    have hballc := RicciFlow.Geometry.eventually_riemannianEDistOf_lt (K.lim.metric t₀) (lf s)
      (ENNReal.ofReal_pos.mpr hrc)
    refine ⟨lf ⁻¹' (UK ∩ {z | riemannianEDistOf (K.lim.metric t₀) (lf s) z < ENNReal.ofReal rc})
      ∩ gg ⁻¹' U₀, inter_mem (hlfcont.continuousAt.preimage_mem_nhds (inter_mem hUK hballc))
      (hggc.continuousAt.preimage_mem_nhds hU₀), ?_⟩
    have ht₀w : t₀ ∈ Icc (t₀ - δc) (t₀ + δc) := ⟨by linarith, by linarith⟩
    filter_upwards [hevc, hτ.eventually (Icc_mem_nhds (by linarith) (by linarith) :
      Icc (t₀ - δc) (t₀ + δc) ∈ 𝓝 t₀)] with k hk hτk
    obtain ⟨hw, hbd⟩ := hk
    intro s₁ hs₁ s₂ hs₂ hs₁I hs₂I hs₁₂
    have hdt : t₀ ∈ (K.chart k).times := (hw ht₀w).1
    rw [hDdef k s₁ s₂ hdt]
    rw [hwl k hw (K.toCarrier k (lf s₁)) ⟨t₀, ht₀w⟩ ⟨τ k, hτk⟩,
      hwl k hw (K.toCarrier k (lf s₂)) ⟨t₀, ht₀w⟩ ⟨τ k, hτk⟩]
    have h1 := hbd ⟨τ k, hτk⟩ (lf s₁) (lf s₂) hs₁.1.2 hs₂.1.2
    have hK : riemannianEDistOf (K.lim.metric t₀) (lf s₁) (lf s₂) =
        edist (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₁)) (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₂)) := by
      rw [← slice_eq_of_toSpaceTime_eq _ _ htxK ht₀K (hlf s₁),
        ← slice_eq_of_toSpaceTime_eq _ _ htxK ht₀K (hlf s₂)]
      exact (hisoK _ hs₁.1.1 _ hs₂.1.1).symm
    have h₀ : edist (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₁)) (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₂)) ≤
        ℓ s₁ s₂ := by
      rw [hiso₀ _ hs₁.2 _ hs₂.2]
      have h := edistOf_le_metricPathELength (K₀.lim.metric t₀) hs₁₂
        (hγs.mono (Icc_subset_Icc hs₁I.1 hs₂I.2))
      simpa only [gg, hcl_eq s₁ hs₁I, hcl_eq s₂ hs₂I] using h
    calc _ = edist ((K.chart k).slice ⟨τ k, (hw hτk).1⟩ (K.toCarrier k (lf s₁)))
          ((K.chart k).slice ⟨τ k, (hw hτk).1⟩ (K.toCarrier k (lf s₂))) := rfl
      _ ≤ ENNReal.ofReal 2 * riemannianEDistOf (K.lim.metric t₀) (lf s₁) (lf s₂) := h1
      _ ≤ 2 * ℓ s₁ s₂ := by
        rw [hK, ENNReal.ofReal_ofNat]
        exact mul_le_mul' le_rfl h₀
  -- a common window for the row worldlines
  have hlo : min (s' : ℝ) t₀ ∈ interior K.lim.times :=
    hintKW _ (hWseg _ ⟨le_rfl, min_le_max⟩)
  have hhi : max (s' : ℝ) t₀ ∈ interior K.lim.times :=
    hintKW _ (hWseg _ ⟨min_le_max, le_rfl⟩)
  obtain ⟨η₁, hη₁, hη₁s⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hlo)
  obtain ⟨η₂, hη₂, hη₂s⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hhi)
  have hm₁ := min_le_left η₁ η₂
  have hm₂ := min_le_right η₁ η₂
  have hmpos : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  set η : ℝ := min η₁ η₂ / 2 with hη_def
  have hA : min (s' : ℝ) t₀ - η ∈ interior K.lim.times := hη₁s (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hB : max (s' : ℝ) t₀ + η ∈ interior K.lim.times := hη₂s (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hwin : Icc (min (s' : ℝ) t₀ - η) (max (s' : ℝ) t₀ + η) ⊆ interior K.lim.times :=
    K.lim.ordConnected_times.interior.out hA hB
  have hstage : ∀ᶠ k in atTop,
      Icc (min (s' : ℝ) t₀ - η) (max (s' : ℝ) t₀ + η) ⊆ (K.chart k).openTimes := by
    filter_upwards [K.eventually_embedding] with k hk z hz
    have hzlim := hwin hz
    exact ⟨hk.1 (interior_subset hzlim), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hzlim) hk.1)⟩
  have hlo₁ := min_le_left (s' : ℝ) t₀
  have hlo₂ := min_le_right (s' : ℝ) t₀
  have hhi₁ := le_max_left (s' : ℝ) t₀
  have hhi₂ := le_max_right (s' : ℝ) t₀
  have ht₀win : t₀ ∈ Icc (min (s' : ℝ) t₀ - η) (max (s' : ℝ) t₀ + η) :=
    ⟨by linarith, by linarith⟩
  have hτw : ∀ᶠ k in atTop, τ k ∈ Icc (min (s' : ℝ) t₀ - η) (max (s' : ℝ) t₀ + η) :=
    hτ.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hzw : ∀ᶠ k in atTop, (qz k).2 ∈ Icc (min (s' : ℝ) t₀ - η) (max (s' : ℝ) t₀ + η) :=
    ((continuous_snd.tendsto (b, (s' : ℝ))).comp hqz).eventually
      (Icc_mem_nhds (by linarith) (by linarith))
  have hpy := convergenceChart_spatial_proximity K hintKt₀ p
    ((continuous_fst.tendsto (p, t₀)).comp hqy) hτ (by positivity : 0 < δ / 4)
  have hpz := convergenceChart_spatial_proximity K hintKt₀ b
    ((continuous_fst.tendsto (b, (s' : ℝ))).comp hqz) hτ (by positivity : 0 < δ / 4)
  have hmid : 2 * ℓ 0 1 < ENNReal.ofReal (δ / 4) := by
    have h1 : 2 * ℓ 0 1 < 2 * ENNReal.ofReal r := by
      rw [mul_comm 2 (ℓ 0 1), mul_comm 2 (ENNReal.ofReal r)]
      exact ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hγl
    refine h1.trans_le ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have : r ≤ δ / 8 := min_le_right _ _
    linarith
  filter_upwards [hchain, hey, hez, hstage, hτw, hzw, hpy, hpz] with
    k hD hyk hzk hsk hτk hzk' hpyk hpzk
  obtain ⟨hky, -, hyeq⟩ := hyk
  obtain ⟨hkz, -, hzeq⟩ := hzk
  change riemannianEDistOf ((Z (φ (i k + M))).shiftMetric ((X (some (i k))).time : ℝ))
    ((X (some (i k))).point.val : (Z (φ (i k + M))).M)
    ((X' (some (i k))).point.val : (Z (φ (i k + M))).M) < ENNReal.ofReal δ
  rw [← hyeq, ← hzeq]
  have hwz := hwl k hsk (K.toCarrier k (qz k).1) ⟨(qz k).2, hzk'⟩ ⟨τ k, hτk⟩
  have hwp := hwl k hsk (K.toCarrier k p) ⟨τ k, hτk⟩ ⟨t₀, ht₀win⟩
  have hwb := hwl k hsk (K.toCarrier k b) ⟨τ k, hτk⟩ ⟨t₀, ht₀win⟩
  have hD' := hD
  rw [hDdef k 0 1 (hsk ht₀win).1, hlf0, hlf1, ← hwp, ← hwb] at hD'
  have hYP : riemannianEDistOf ((Z (φ (i k + M))).shiftMetric (τ k))
      (((K.chart k).toSpaceTime (K.toCarrier k (qy k).1, ⟨τ k, hky⟩)).point.val :
        (Z (φ (i k + M))).M)
      (((K.chart k).toSpaceTime (K.toCarrier k p, ⟨τ k, (hsk hτk).1⟩)).point.val :
        (Z (φ (i k + M))).M) < ENNReal.ofReal (δ / 4) := by
    exact (riemannianEDistOf_comm _ _ _).trans_lt (hpyk hky)
  have hBZ : riemannianEDistOf ((Z (φ (i k + M))).shiftMetric (τ k))
      (((K.chart k).toSpaceTime (K.toCarrier k b, ⟨τ k, (hsk hτk).1⟩)).point.val :
        (Z (φ (i k + M))).M)
      (((K.chart k).toSpaceTime (K.toCarrier k (qz k).1, ⟨τ k, (hsk hτk).1⟩)).point.val :
        (Z (φ (i k + M))).M) < ENNReal.ofReal (δ / 4) :=
    hpzk (hsk hτk).1
  change riemannianEDistOf ((Z (φ (i k + M))).shiftMetric (τ k)) _ _ < ENNReal.ofReal δ
  rw [hwz]
  have hsum : ENNReal.ofReal (δ / 4) + (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4)) ≤
      ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  exact (((riemannianEDistOf_triangle _ _ _ _).trans
    (add_le_add le_rfl (riemannianEDistOf_triangle _ _ _ _))).trans_lt
    (ENNReal.add_lt_add hYP (ENNReal.add_lt_add (hD'.trans_lt hmid) hBZ))).trans_le hsum

/-- **`Thm1528WindowSpatialModulusStatement`** (l.4836–4846, on windows):
`selbr_window_spatial_modulus_gen` along `φ ∘ κ`, with `shiftMetric s = g_{Tᵢ + s}`. -/
theorem thm1528WindowSpatialModulus : Thm1528WindowSpatialModulusStatement.{u} E := by
  intro _ Y Z _ φ R C _ κ _ a ha M hlt hS X hconv hx δ hδ
  obtain ⟨U, hU, hUb⟩ := selbr_window_spatial_modulus_gen hlt hS
    (limitRowWindow_nontrivial ha hlt hS) X hconv hx hδ
  refine ⟨U, hU, fun X' hX' hc' => ?_⟩
  filter_upwards [hUb X' hX' hc'] with k hk
  rw [← LimitRow.shiftMetric_apply]
  exact hk

end RicciFlow.Bamler.Structure
