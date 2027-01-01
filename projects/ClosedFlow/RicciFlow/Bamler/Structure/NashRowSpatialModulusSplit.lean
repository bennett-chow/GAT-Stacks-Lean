/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowRadiusModulusSplit
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmRadiusModulus

/-! # The spatial modulus child of `NashRowRadiusModulusStatement'`, over one limit child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4836–4846 (the
uniform charts of Lemma 9.23, the `2`-Lipschitz maps `ψ_k`, worldlines), in the general setting
`Setting P C W H_n` with restriction-branch rows `NashSupportRow'`.

`NashRowSpatialModulusStatement'` (`NashRowRadiusModulusSplit.lean`) is closed over two children
(`nashRowSpatialModulus'_of_children`), along the two halves of the proof of
`tdrrm_spatial_modulus` (`NoncollapsedRFLimitTdrrmRadiusModulus.lean` l.297–634):

* `LimitChartPathNeighbourhoodStatement` (child, the limit half, l.314–477 and the
  local-isometry steps l.503–535; no rows): at `x ∈ ℛ*` below the top, one neighbourhood `U`
  of `x` such that every `q ∈ U` has time within `δ` of that of `x` and, along a further
  subsequence of every subsequence, one convergence chart `K` represents `x = K(p, t₀)` and
  `q = K(b, s')`, with the time window between `t₀` and `s'` interior to the chart times, and a
  continuous path `a` from `p` to `b` whose local `g_{t₀}`-distances are bounded by an additive
  `ℓ` with `2 ℓ(0, 1) < δ / 2`.
* `NashRowChartPathCloseStatement'` (the row half, l.420–432 and l.478–634; proved,
  `nashRowChartPathClose'`): in one such chart, families converging to `K(p, t₀)` and
  `K(b, s')` are eventually `δ`-close in the rows, at the time of the first family.

With the row half proved, `NashRowSpatialModulusStatement'` rests on the limit child alone
(`nashRowSpatialModulus'_of_limit`).

The glue is the subsequence principle (`eventually_of_forall_subseq`) and the reindexing of the
converging families (`extend_comp`, `PointConvergesWithin.comp_strictMono`).

Not used: `NashRowStarCoverStatement'`, `NashTransferCoreStatement'` and its consumers,
`NashRowOriginalRadius*`, assertion (g) of `Lem_tdrrm`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The limit child -/

/-- **Child: the reference-chart neighbourhood with chart paths** (l.4836–4846, the uniform
charts of Lemma 9.23; the limit half of `tdrrm_spatial_modulus`, no rows). Let `x ∈ ℛ*` lie
below a later limit time and `δ > 0`. There is a neighbourhood `U` of `x` such that every
`q ∈ U` has `|t(q) - t(x)| < δ` and, for every subsequence `σ`, there are a further subsequence
`ns` and a convergence chart `K` along `σ ∘ ns` with `x = K(p, t₀)`, `q = K(b, s')`,
`[min s' t₀, max s' t₀]` in the interior of the chart times, and a continuous path `a` from `p`
to `b` with an additive `ℓ` on `[0, 1]` bounding the `g_{t₀}`-distances of `a` locally, and
`2 ℓ(0, 1) < δ / 2`.

*Why true.* The proof of `tdrrm_spatial_modulus`, l.314–477: `U = K₀(B_{g_{t₀}}(p₀, r) × (t₀ -
δ', t₀ + δ'))` in a reference chart `K₀` from `hcharts id` (`uniformChartAt_of_export`,
`lemma923_chart_uniform_bounded`), with `r ≤ δ / 8` and the window inside the clause's
neighbourhood and the interior of the times of `K₀` (`ConvergenceChart.mem_interior_times`).
For `σ`, `hcharts σ` gives `K` covering that neighbourhood; the worldline of `p'` in `K₀` is one
in `K` (`exists_worldline_of_transitionsTimeIndependent`, the `H`-concentrated limit), giving
`b`; a path `γ` of `K₀` from `p₀` to `p'` of `g_{t₀}`-length `< r` (`exists_lt_of_edistOf_lt`)
is carried to `a` in `K` at time `t₀` (continuous through the open embeddings), with
`ℓ = metricPathELength γ` (additive by `metricPathELength_add'`); the local bound is
`localIsometry` of both charts at `t₀` and `edistOf_le_metricPathELength` (l.503–535). Est.
180–200 lines, mostly copied. -/
def LimitChartPathNeighbourhoodStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) {H : ℝ≥0}
    (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ x : (P none).flow.SpaceTime, (∃ s ∈ (P none).times, (x.time : ℝ) < s) →
    x ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
    ∀ δ : ℝ, 0 < δ → ∃ U ∈ 𝓝 x, ∀ q ∈ U, |(q.time : ℝ) - x.time| < δ ∧
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ K : ConvergenceChart (fun o => P (o.map (σ ∘ ns))) (C.reindex (Option.map (σ ∘ ns))) W,
      ∃ (p b : K.lim.Carrier) (t₀ s' : ℝ) (ht₀ : t₀ ∈ K.lim.times) (hs' : s' ∈ K.lim.times),
        K.lim.toSpaceTime (p, ⟨t₀, ht₀⟩) = x ∧ K.lim.toSpaceTime (b, ⟨s', hs'⟩) = q ∧
        Icc (min s' t₀) (max s' t₀) ⊆ interior K.lim.times ∧
        ∃ (a : ℝ → K.lim.Carrier) (ℓ : ℝ → ℝ → ℝ≥0∞), Continuous a ∧ a 0 = p ∧ a 1 = b ∧
          (∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ a₃ → a₃ ≤ 1 →
            ℓ a₁ a₂ + ℓ a₂ a₃ = ℓ a₁ a₃) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∃ O ∈ 𝓝 s, ∀ s₁ ∈ O, ∀ s₂ ∈ O, s₁ ∈ Icc (0 : ℝ) 1 →
            s₂ ∈ Icc (0 : ℝ) 1 → s₁ ≤ s₂ →
            riemannianEDistOf (K.lim.metric t₀) (a s₁) (a s₂) ≤ ℓ s₁ s₂) ∧
          2 * ℓ 0 1 < ENNReal.ofReal (δ / 2)

/-! ## The row child -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **Child: row closeness through one chart along a path** (l.4836–4846, `ψ_k` eventually
`2`-Lipschitz, worldlines; the row half of `tdrrm_spatial_modulus`). Let `K` be a convergence
chart along a subsequence `m`, `x = K(p, t₀)` and `q = K(b, s')` with `[min s' t₀, max s' t₀]`
in the interior of the chart times, `a` a continuous path from `p` to `b` whose local
`g_{t₀}`-distances are bounded by an additive `ℓ` on `[0, 1]`, and `2 ℓ(0, 1) < δ / 2`. If
`ys → x` and `zs → q` within `C` along `m`, then eventually
`d_{g_{t(ys_k)}}(ys_k, zs_k) < δ` in the rows `ρ_{m(k)}`.

*Why true.* The proof of `tdrrm_spatial_modulus`, l.420–432 and l.478–634: in `K`,
`ys_k = (chart k)(qy_k)`, `zs_k = (chart k)(qz_k)` with `qy_k → (p, t₀)`, `qz_k → (b, s')`
(`ConvergenceChart.convergesIff_self`). The chain estimate (`eventually_le_of_local_chain`,
`exists_local_eventually_edist_le_pair` near each `a(s)`): at the time `τ_k = t(ys_k)` the row
points of `(chart k)(a(0), t₀)` and `(chart k)(a(1), t₀)` are eventually `2 ℓ(0, 1)`-close.
Moving row points along worldlines in the window (`NashSupportRow'.interior_worldline` with
`hS.hConcentrated`, windows interior by `eventually_embedding`; it replaces
`row_chart_worldline`) and the row slice distances (`NashSupportRow'.slice_edist`; it replaces
the definitional `L.g`-identity), the two end gaps are `< δ / 4` (`chart_spatial_proximity''`,
private there: copy) and the triangle inequality gives `< δ`. Est. 150–170 lines, mostly
copied. -/
def NashRowChartPathCloseStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (_hS : Setting P C W (bamlerHn (Module.finrank ℝ E))),
    ∀ (τ₀ Y₀ : ℝ) (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k))),
    ∀ (m : ℕ → ℕ), StrictMono m →
    ∀ (K : ConvergenceChart (fun o => P (o.map m)) (C.reindex (Option.map m)) W)
      (p b : K.lim.Carrier) (t₀ s' : ℝ) (ht₀ : t₀ ∈ K.lim.times) (hs' : s' ∈ K.lim.times),
    Icc (min s' t₀) (max s' t₀) ⊆ interior K.lim.times →
    ∀ (a : ℝ → K.lim.Carrier) (ℓ : ℝ → ℝ → ℝ≥0∞), Continuous a → a 0 = p → a 1 = b →
    (∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ a₃ → a₃ ≤ 1 → ℓ a₁ a₂ + ℓ a₂ a₃ = ℓ a₁ a₃) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∃ O ∈ 𝓝 s, ∀ s₁ ∈ O, ∀ s₂ ∈ O, s₁ ∈ Icc (0 : ℝ) 1 →
      s₂ ∈ Icc (0 : ℝ) 1 → s₁ ≤ s₂ →
      riemannianEDistOf (K.lim.metric t₀) (a s₁) (a s₂) ≤ ℓ s₁ s₂) →
    ∀ δ : ℝ, 0 < δ → 2 * ℓ 0 1 < ENNReal.ofReal (δ / 2) →
    ∀ ys zs : ∀ k, (P (some (m k))).flow.SpaceTime,
    (C.reindex (Option.map m)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map m)) (K.lim.toSpaceTime (p, ⟨t₀, ht₀⟩)) ys o).time)
      (fun o => (extend (P := fun o => P (o.map m)) (K.lim.toSpaceTime (p, ⟨t₀, ht₀⟩)) ys o).point)
      W →
    (C.reindex (Option.map m)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map m)) (K.lim.toSpaceTime (b, ⟨s', hs'⟩)) zs o).time)
      (fun o => (extend (P := fun o => P (o.map m)) (K.lim.toSpaceTime (b, ⟨s', hs'⟩)) zs o).point)
      W →
    ∀ᶠ k in atTop, riemannianEDistOf ((ρ (m k)).metric (ys k).time)
      ((ρ (m k)).point (ys k)) ((ρ (m k)).point (zs k)) < ENNReal.ofReal δ

/-! ## The assembly -/

/-- **`NashRowSpatialModulusStatement'` over the limit and row children** (l.4836–4846), the
two halves of `tdrrm_spatial_modulus`. Take `U` from the limit child; for `q ∈ U` and `zs → q`,
along a further subsequence of every subsequence the chart of the limit child carries the
reindexed families `ys → x = K(p, t₀)`, `zs → q = K(b, s')`, and the row child gives the
bound; the subsequence principle gives the whole sequence. -/
theorem nashRowSpatialModulus'_of_children (hlim : LimitChartPathNeighbourhoodStatement.{u})
    (hrow : NashRowChartPathCloseStatement'.{u} E) :
    NashRowSpatialModulusStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ _ ρ _ x hxB hx ys hys δ hδ
  obtain ⟨U, hU, hUq⟩ := hlim P C W hS hIn x hxB hx δ hδ
  refine ⟨U, hU, fun q hq => ⟨(hUq q hq).1, fun zs hzs => ?_⟩⟩
  apply _root_.Bamler.MetricFlow.SmoothConvergence.eventually_of_forall_subseq
  intro σ hσ
  obtain ⟨ns, hns, K, p, b, t₀, s', ht₀, hs', hpx, hbq, hwin, a, ℓ, hac, ha0, ha1, hadd, hloc,
    hℓ⟩ := (hUq q hq).2 σ hσ
  have hm : StrictMono (σ ∘ ns) := hσ.comp hns
  have hyκ := (pointConvergesWithin_congr (C := C.reindex (Option.map (σ ∘ ns)))
    (extend_comp (P := P) (σ ∘ ns) x ys) W).mp (hys.comp_strictMono hm)
  have hzκ := (pointConvergesWithin_congr (C := C.reindex (Option.map (σ ∘ ns)))
    (extend_comp (P := P) (σ ∘ ns) q zs) W).mp (hzs.comp_strictMono hm)
  rw [← hpx] at hyκ
  rw [← hbq] at hzκ
  exact ⟨ns, hns, hrow P C W hS τ₀ Y₀ ρ (σ ∘ ns) hm K p b t₀ s' ht₀ hs' hwin a ℓ hac ha0 ha1
    hadd hloc δ hδ hℓ (fun k => ys ((σ ∘ ns) k)) (fun k => zs ((σ ∘ ns) k)) hyκ hzκ⟩

/-! ## The row child, proved -/

section Proximity

universe v

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- Near an interior chart point, stage slices of nearby chart points are eventually close
(copy of the private `chart_spatial_proximity''` of `NoncollapsedRFLimitTdrrmRadiusModulus`). -/
private theorem chart_spatial_proximity_nash (K : ConvergenceChart P C J) {t₀ : ℝ}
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

end Proximity

/-- **`NashRowChartPathCloseStatement'`** (l.4836–4846), the row half of
`tdrrm_spatial_modulus` (l.420–432, l.478–634) for restriction-branch rows:
`row_chart_worldline` is replaced by `NashSupportRow'.interior_worldline` on windows in the
interior of the stage chart times, and the definitional row slice distance by
`NashSupportRow'.slice_edist`. -/
theorem nashRowChartPathClose' : NashRowChartPathCloseStatement'.{u} E := by
  intro I P A C W hS τ₀ Y₀ ρ m hm K p b t₀ s' ht₀ hs' hwin a ℓ hac ha0 ha1 hadd hloc δ hδ hℓ
    ys zs hys hzs
  classical
  have hseg_t₀ : t₀ ∈ Icc (min s' t₀) (max s' t₀) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hintKt₀ : t₀ ∈ interior K.lim.times := hwin hseg_t₀
  -- row slice distances and interior worldlines in the stage charts
  have hsl : ∀ k (c₁ c₂ : (K.chart k).Carrier) (t : ℝ) (ht : t ∈ (K.chart k).times),
      edist ((K.chart k).slice ⟨t, ht⟩ c₁) ((K.chart k).slice ⟨t, ht⟩ c₂) =
        riemannianEDistOf ((ρ (m k)).metric t)
          ((ρ (m k)).point ((K.chart k).toSpaceTime (c₁, ⟨t, ht⟩)))
          ((ρ (m k)).point ((K.chart k).toSpaceTime (c₂, ⟨t, ht⟩))) :=
    fun k c₁ c₂ t ht => (ρ (m k)).slice_edist ⟨t, (K.chart k).times_subset ht⟩ _ _
  have hwl : ∀ k {c d : ℝ} (hcd : Icc c d ⊆ interior (K.chart k).times)
      (y : (K.chart k).Carrier) (s t : Icc c d),
      (ρ (m k)).point ((K.chart k).toSpaceTime (y, ⟨s, interior_subset (hcd s.2)⟩)) =
        (ρ (m k)).point ((K.chart k).toSpaceTime (y, ⟨t, interior_subset (hcd t.2)⟩)) :=
    fun k _ _ hcd y s t => (ρ (m k)).interior_worldline (hS.hConcentrated (some (m k)))
      (K.chart k) hcd y s t
  -- the converging families in the chart `K`
  obtain ⟨qy, hey, hqy⟩ := (K.convergesIff_self p ⟨t₀, ht₀⟩ _).mp hys
  obtain ⟨qz, hez, hqz⟩ := (K.convergesIff_self b ⟨s', hs'⟩ _).mp hzs
  set τ : ℕ → ℝ := fun k => (qy k).2 with hτ_def
  have hτ : Tendsto τ atTop (𝓝 t₀) := (continuous_snd.tendsto (p, t₀)).comp hqy
  -- the chain estimate at time `t₀`
  let D : ℕ → ℝ → ℝ → ℝ≥0∞ := fun k s₁ s₂ =>
    if h : t₀ ∈ (K.chart k).times then
      riemannianEDistOf ((ρ (m k)).metric (τ k))
        ((ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (a s₁), ⟨t₀, h⟩)))
        ((ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (a s₂), ⟨t₀, h⟩)))
    else 0
  have hDdef : ∀ k s₁ s₂ (h : t₀ ∈ (K.chart k).times), D k s₁ s₂ =
      riemannianEDistOf ((ρ (m k)).metric (τ k))
        ((ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (a s₁), ⟨t₀, h⟩)))
        ((ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (a s₂), ⟨t₀, h⟩))) :=
    fun k s₁ s₂ h => by simp only [D, h, ↓reduceDIte]
  have hchain : ∀ᶠ k in atTop, D k 0 1 ≤ 2 * ℓ 0 1 := by
    refine eventually_le_of_local_chain (fun k a₁ a₂ a₃ => ?_) hadd ?_
    · by_cases h : t₀ ∈ (K.chart k).times
      · rw [hDdef k a₁ a₃ h, hDdef k a₁ a₂ h, hDdef k a₂ a₃ h]
        exact riemannianEDistOf_triangle _ _ _ _
      · simp [D, h]
    intro s hs
    obtain ⟨rc, hrc, δc, hδc, hwinc, hevc⟩ := exists_local_eventually_edist_le_pair K hintKt₀
      (a s)
    obtain ⟨O, hO, hOb⟩ := hloc s hs
    have hballc := RicciFlow.Geometry.eventually_riemannianEDistOf_lt (K.lim.metric t₀) (a s)
      (ENNReal.ofReal_pos.mpr hrc)
    refine ⟨O ∩ a ⁻¹' {z | riemannianEDistOf (K.lim.metric t₀) (a s) z < ENNReal.ofReal rc},
      inter_mem hO (hac.continuousAt.preimage_mem_nhds hballc), ?_⟩
    have ht₀w : t₀ ∈ Icc (t₀ - δc) (t₀ + δc) := ⟨by linarith, by linarith⟩
    filter_upwards [hevc, K.eventually_embedding, hτ.eventually (Icc_mem_nhds (by linarith)
      (by linarith) : Icc (t₀ - δc) (t₀ + δc) ∈ 𝓝 t₀)] with k hk hemb hτk
    obtain ⟨hw, hbd⟩ := hk
    have hwi : Icc (t₀ - δc) (t₀ + δc) ⊆ interior (K.chart k).times :=
      hwinc.trans (interior_mono hemb.1)
    intro s₁ hs₁ s₂ hs₂ hs₁I hs₂I hs₁₂
    have hdt : t₀ ∈ (K.chart k).times := (hw ht₀w).1
    rw [hDdef k s₁ s₂ hdt]
    have e1 : (ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (a s₁), ⟨t₀, hdt⟩)) =
        (ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (a s₁), ⟨τ k, (hw hτk).1⟩)) :=
      hwl k hwi (K.toCarrier k (a s₁)) ⟨t₀, ht₀w⟩ ⟨τ k, hτk⟩
    have e2 : (ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (a s₂), ⟨t₀, hdt⟩)) =
        (ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (a s₂), ⟨τ k, (hw hτk).1⟩)) :=
      hwl k hwi (K.toCarrier k (a s₂)) ⟨t₀, ht₀w⟩ ⟨τ k, hτk⟩
    rw [e1, e2, ← hsl k _ _ (τ k) (hw hτk).1]
    calc _ ≤ ENNReal.ofReal 2 * riemannianEDistOf (K.lim.metric t₀) (a s₁) (a s₂) :=
          hbd ⟨τ k, hτk⟩ (a s₁) (a s₂) hs₁.2 hs₂.2
      _ ≤ 2 * ℓ s₁ s₂ := by
        rw [ENNReal.ofReal_ofNat]
        exact mul_le_mul' le_rfl (hOb s₁ hs₁.1 s₂ hs₂.1 hs₁I hs₂I hs₁₂)
  -- a common window for the row worldlines
  have hlo : min s' t₀ ∈ interior K.lim.times := hwin ⟨le_rfl, min_le_max⟩
  have hhi : max s' t₀ ∈ interior K.lim.times := hwin ⟨min_le_max, le_rfl⟩
  obtain ⟨η₁, hη₁, hη₁s⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hlo)
  obtain ⟨η₂, hη₂, hη₂s⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hhi)
  have hm₁ := min_le_left η₁ η₂
  have hm₂ := min_le_right η₁ η₂
  have hmpos : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  set η : ℝ := min η₁ η₂ / 2 with hη_def
  have hA : min s' t₀ - η ∈ interior K.lim.times := hη₁s (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hB : max s' t₀ + η ∈ interior K.lim.times := hη₂s (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hwin' : Icc (min s' t₀ - η) (max s' t₀ + η) ⊆ interior K.lim.times :=
    K.lim.ordConnected_times.interior.out hA hB
  have hstage : ∀ᶠ k in atTop,
      Icc (min s' t₀ - η) (max s' t₀ + η) ⊆ interior (K.chart k).times := by
    filter_upwards [K.eventually_embedding] with k hk
    exact hwin'.trans (interior_mono hk.1)
  have hlo₁ := min_le_left s' t₀
  have hlo₂ := min_le_right s' t₀
  have hhi₁ := le_max_left s' t₀
  have hhi₂ := le_max_right s' t₀
  have ht₀win : t₀ ∈ Icc (min s' t₀ - η) (max s' t₀ + η) :=
    ⟨by linarith, by linarith⟩
  have hτw : ∀ᶠ k in atTop, τ k ∈ Icc (min s' t₀ - η) (max s' t₀ + η) :=
    hτ.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hzw : ∀ᶠ k in atTop, (qz k).2 ∈ Icc (min s' t₀ - η) (max s' t₀ + η) :=
    ((continuous_snd.tendsto (b, s')).comp hqz).eventually
      (Icc_mem_nhds (by linarith) (by linarith))
  have hpy := chart_spatial_proximity_nash K hintKt₀ p
    ((continuous_fst.tendsto (p, t₀)).comp hqy) hτ (by positivity : 0 < δ / 4)
  have hpz := chart_spatial_proximity_nash K hintKt₀ b
    ((continuous_fst.tendsto (b, s')).comp hqz) hτ (by positivity : 0 < δ / 4)
  filter_upwards [hchain, hey, hez, hstage, hτw, hzw, hpy, hpz] with
    k hD hyk hzk hsk hτk hzk' hpyk hpzk
  obtain ⟨hky, -, hyeq⟩ := hyk
  obtain ⟨hkz, -, hzeq⟩ := hzk
  rw [← hyeq, ← hzeq]
  have hwz : (ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (qz k).1,
        ⟨(qz k).2, hkz⟩)) =
      (ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (qz k).1, ⟨τ k, hky⟩)) :=
    hwl k hsk _ ⟨(qz k).2, hzk'⟩ ⟨τ k, hτk⟩
  have hwp : (ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k p, ⟨τ k, hky⟩)) =
      (ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k p,
        ⟨t₀, interior_subset (hsk ht₀win)⟩)) :=
    hwl k hsk _ ⟨τ k, hτk⟩ ⟨t₀, ht₀win⟩
  have hwb : (ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k b, ⟨τ k, hky⟩)) =
      (ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k b,
        ⟨t₀, interior_subset (hsk ht₀win)⟩)) :=
    hwl k hsk _ ⟨τ k, hτk⟩ ⟨t₀, ht₀win⟩
  have hD' := hD
  rw [hDdef k 0 1 (interior_subset (hsk ht₀win)), ha0, ha1, ← hwp, ← hwb] at hD'
  have hYP : riemannianEDistOf ((ρ (m k)).metric (τ k))
      ((ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (qy k).1, ⟨τ k, hky⟩)))
      ((ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k p, ⟨τ k, hky⟩))) <
      ENNReal.ofReal (δ / 4) := by
    rw [riemannianEDistOf_comm, ← hsl k _ _ (τ k) hky]
    exact hpyk hky
  have hBZ : riemannianEDistOf ((ρ (m k)).metric (τ k))
      ((ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k b, ⟨τ k, hky⟩)))
      ((ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k (qz k).1, ⟨τ k, hky⟩))) <
      ENNReal.ofReal (δ / 4) := by
    rw [← hsl k _ _ (τ k) hky]
    exact hpzk hky
  rw [hwz]
  calc _ ≤ _ := riemannianEDistOf_triangle _ _
        ((ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k p, ⟨τ k, hky⟩))) _
    _ ≤ _ := add_le_add le_rfl (riemannianEDistOf_triangle _ _
        ((ρ (m k)).point ((K.chart k).toSpaceTime (K.toCarrier k b, ⟨τ k, hky⟩))) _)
    _ < ENNReal.ofReal (δ / 4) + (ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 4)) :=
        ENNReal.add_lt_add hYP (ENNReal.add_lt_add (hD'.trans_lt hℓ) hBZ)
    _ ≤ ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        linarith

/-- **`NashRowSpatialModulusStatement'` over the limit child alone.** -/
theorem nashRowSpatialModulus'_of_limit (hlim : LimitChartPathNeighbourhoodStatement.{u}) :
    NashRowSpatialModulusStatement'.{u} E :=
  nashRowSpatialModulus'_of_children hlim nashRowChartPathClose'

end RicciFlow.Bamler.Structure
