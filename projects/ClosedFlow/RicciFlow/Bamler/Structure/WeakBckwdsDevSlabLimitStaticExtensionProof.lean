/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitFlatSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabRowsAlmostStaticProof
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560KernelIdentityTranslationRoute
import RicciFlow.Bamler.Structure.LimitRowChartTimesNontrivialProof

/-! # (B3-a) the slab limit is static on `[-131, -1]`: the split (J241)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199 (`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`, the `𝔽`-limit of the almost static rows is static).

J230's (B3-a) `WeakBckwdsDevSlabLimitStaticExtensionStatement` is closed here
(`weakBckwdsDevSlabLimitStaticExtension_of_worldlineChart`) over one open child:

* **(a-1) PROVED** `weakBckwdsDevSlabLimitRegularRicciFlat`: every regular chart of the slab
  limit is Ricci flat at every chart time `s < 0`. J117's almost static slab rows
  (`weakBckwdsDevSlabRowsAlmostStatic`) give hypothesis (B) of Theorem 15.60
  (`thm1560RicciEnergyVanishes_of_rowsAlmostStatic`, the argument of
  `codimTwo_ricciEnergyVanishes`); Theorem 15.60 (1) (`thm1560RicciFlat_of_localCharts_closed
  limitRowLocalChartsAlong_glue`) with the Setting `IsLimitRowSlabLimit.exists_setting_restrict`
  gives `Ric = 0` at interior chart times, and `regularChart_ricci_eq_zero_of_interior` with a
  second chart time (`limitRowChartTimesNontrivial`) at every chart time `s < 0`.
* **(a-2) Bamler II input + Bamler III obligation** `WeakBckwdsDevSlabLimitWorldlineChartStatement`:
  given (a-1), a compact set `K` of a chart slice at `s∞ ∈ [-131, -1]` has an open
  neighbourhood `V` carried by the worldlines into a regular chart `c'` over a neighbourhood of
  `[-131, -1]`, through a smooth map `f` fixing the points at time `s∞` and pulling every
  `g'_s`, `s ∈ [-131, -1]`, back to `g_{s∞}`.

Glue (proved): `K = e(B̄(0, ρ'))` is compact (`e` is smooth on `B(0, ρ) ⊇ B̄(0, ρ')`); `e' = f ∘ e`
is smooth and injective on `B(0, ρ')` (`c(·, s∞)` is injective), the chain rule and the pullback
identity of (a-2) give `g'_s(de' u, de' u) = g_{s∞}(de u, de u) = ‖u‖²`, and
`c'(e' w, s∞) = c(e w, s∞)`.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-S/P/R/W), (K′), (D), (D-K),
(K1), (K1-a), (SC) or (FX) is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (a-1) PROVED: the regular part of the slab limit is Ricci flat before `0` -/

/-- **Hypothesis (B) of Theorem 15.60 from almost static rows.** If the rows are
`(δᵢ, 1)`-static (scale normalized) with `δᵢ → 0`, the Ricci energy vanishes on every compact
subinterval of `(-∞, 0)` (the argument of `codimTwo_ricciEnergyVanishes`). -/
theorem thm1560RicciEnergyVanishes_of_rowsAlmostStatic {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hZ : LimitRowsAlmostStaticSelfsimilar Z) : Thm1560RicciEnergyVanishes Z := by
  obtain ⟨δ, hδ, hst⟩ := hZ
  intro t₁ t₂ ht₂
  set ε' : ℝ := min (-t₂) (1 / (|t₁| + 1))
  have hε0 : 0 < ε' := lt_min (by linarith) (by positivity)
  have hev : ∀ᶠ i in atTop, δ i < ε' := hδ.eventually (gt_mem_nhds hε0)
  have hup : Tendsto (fun i => ENNReal.ofReal (δ i)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with i hi
  have hA := (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).1 (hst i).1
  have hδ0 : 0 < δ i := hA.epsilon_pos
  have hε2 : δ i ≤ -t₂ := hi.le.trans (min_le_left _ _)
  have hε1 : δ i ≤ 1 / (|t₁| + 1) := hi.le.trans (min_le_right _ _)
  have hinv : |t₁| + 1 ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hδ0]
    simpa using hε1
  have hsub : Icc ((Z i).T + t₁) ((Z i).T + t₂) ⊆
      Icc (splittingStart (Z i).T (δ i) 1) (splittingEnd (Z i).T (δ i) 1) := by
    apply Icc_subset_Icc
    · simp only [splittingStart, one_pow, mul_one]
      have := neg_abs_le t₁
      linarith
    · simp only [splittingEnd, one_pow, mul_one]
      linarith
  have hE := hA.ricci_energy
  simp only [staticRicciEnergy, one_pow, ENNReal.ofReal_one, one_mul] at hE
  exact (lintegral_mono_set hsub).trans hE

/-- **(a-1) PROVED: the slab limit is Ricci flat on its regular charts before `0`** (Bamler III,
lines 7186–7199; Theorem 15.60 (1)). Along every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows,
`Ric(g'_s) = 0` on every regular chart `c` at every chart time `s < 0`. -/
theorem weakBckwdsDevSlabLimitRegularRicciFlat [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M} (h : WeakBckwdsRowHyps n Y X D ε y U ψ)
    {t : ℕ → ℝ} (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) {κ₀ : ℕ → ℕ}
    {Rl : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr)
    (c : Rl.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times) (hs0 : s < 0) (q : c.Carrier) :
    metricRicciAt (c.metric s) q = 0 := by
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hB : Thm1560RicciEnergyVanishes (weakBckwdsDevSlabRows h L hξ hD) :=
    thm1560RicciEnergyVanishes_of_rowsAlmostStatic
      (weakBckwdsDevSlabRowsAlmostStatic n Y X D ε y U ψ h t L ξ hξ hD)
  have hRic : Thm1560RicciFlatStatement.{u} E :=
    thm1560RicciFlat_of_localCharts_closed limitRowLocalChartsAlong_glue
  have hint : ∀ σ ∈ interior c.times, σ < 0 → ∀ q', metricRicciAt (c.metric σ) q' = 0 := by
    intro σ hσ hσ0 q'
    obtain ⟨N, hN⟩ := hlim.exists_setting_restrict htol (σ - 1)
    obtain ⟨hlt, hS⟩ := hN N le_rfl
    exact hRic Y _ htol hB κ₀ Rl Cr hlim (σ - 1) N hlt hS c σ (interior_subset hσ) q'
      ⟨regularChart_toSpaceTime_mem_regularPart_of_interior c q' hσ (interior_subset hσ),
        (show σ - 1 < σ by linarith), hσ0⟩
  obtain ⟨t₂, ht₂, ht₂s⟩ := limitRowChartTimesNontrivial Y _ κ₀ Rl Cr hlim c s hs hs0 ⟨q⟩
  exact regularChart_ricci_eq_zero_of_interior c hs ht₂ ht₂s hs0 hint q

/-! ## (a-2) Bamler II input + Bamler III obligation: the static worldline chart -/

variable (E) in
/-- **(a-2) Bamler II input + Bamler III obligation: the static worldline chart** (Bamler III,
`Lem_weak_bckwds_pseudo`, lines 7186–7199, `ℛ = ℛ_{-1} × ℝ₋`; Bamler II Thm 9.31 and the
unscathed-worldline clause of the regular part). Hypotheses of (B3-a), together with the
conclusion of (a-1): every regular chart of the slab limit is Ricci flat before `0`. For a
regular chart `c`, a time `s∞ ∈ [-131, -1]` of `c` and a compact set `K` of `c.Carrier`, there
are a regular chart `c'` with `[-131, -1] ⊆ interior c'.times`, an open `V ⊇ K` and a map
`f : c.Carrier → c'.Carrier`, smooth on `V`, with `c'(f x, s∞) = c(x, s∞)` on `V` and
`f^* g'_s = g_{s∞}` on `V` for every `s ∈ [-131, -1]`.

*Why true.* The rows are almost static with tolerance `→ 0` on `[Tₖ - ε⁻¹, Tₖ - ε]` (J117), so
the `𝔽`-limit is static on `(-∞, 0)` (lines 7186–7199): the worldlines of `ℛ_{s∞}` survive over
`(-∞, 0)` and `ℛ_{<0} = ℛ_{s∞} × (-∞, 0)` with `∂_t` the time vector (Bamler II Thm 9.31,
`ψₖ^* ∂_t → ∂_t`, and the vanishing Ricci energy). Take `V` a relatively compact open
neighbourhood of `K` in `c.Carrier`, `c'.Carrier = V`, `c'.times = (-132, -1/2)`,
`c'.metric s = g_{s∞}|_V` (a Ricci flow since `Ric(g_{s∞}) = 0` by (a-1)), the slices the
worldlines of `c(V, s∞)`, and `f` the inclusion. The slice maps are local isometries since
`∂_t g = -2 Ric = 0` along the worldlines in every regular chart (a-1); the heat and conjugate
heat conditions are local and hold in the charts of `ℛ` covering the swept set. If `K = ∅` and
`c.Carrier ≠ ∅`, use a nonempty `V`. Size: 250–350 (static worldline flow of `ℛ`; the chart
construction).

*Refute note.* Flat tori of growing size: `Rl` the static `ℝⁿ` flow, `c` the identity chart,
`c' = c`, `V = univ`, `f = id`. Not vacuous: `c'`, `V`, `f` are produced. -/
def WeakBckwdsDevSlabLimitWorldlineChartStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
    (∀ (c : Rl.flow.RegularChart) (s : ℝ), s ∈ c.times → s < 0 →
      ∀ q, metricRicciAt (c.metric s) q = 0) →
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) → ∀ K : Set c.Carrier, IsCompact K →
    ∃ (c' : Rl.flow.RegularChart) (hslim' : slim ∈ c'.times) (V : Set c.Carrier)
      (f : c.Carrier → c'.Carrier),
      Icc (-131 : ℝ) (-1) ⊆ interior c'.times ∧ IsOpen V ∧ K ⊆ V ∧
      ContMDiffOn (𝓡 c.dim) (𝓡 c'.dim) ∞ f V ∧
      (∀ x ∈ V, c'.toSpaceTime (f x, ⟨slim, hslim'⟩) = c.toSpaceTime (x, ⟨slim, hslim⟩)) ∧
      ∀ s ∈ Icc (-131 : ℝ) (-1), ∀ x ∈ V, ∀ v : TangentSpace (𝓡 c.dim) x,
        (c'.metric s).inner (f x) (mfderiv (𝓡 c.dim) (𝓡 c'.dim) f x v)
            (mfderiv (𝓡 c.dim) (𝓡 c'.dim) f x v) = (c.metric slim).inner x v v

/-! ## The glue -/

/-- **(B3-a) over (a-2)**, with (a-1) proved. `K = e(B̄(0, ρ'))` is compact; `e' = f ∘ e`. -/
theorem weakBckwdsDevSlabLimitStaticExtension_of_worldlineChart
    (hW : WeakBckwdsDevSlabLimitWorldlineChartStatement.{u} E) :
    WeakBckwdsDevSlabLimitStaticExtensionStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim c e ρ slim hslim hslI
    hflat ρ' hρ' hρρ'
  obtain ⟨he, hinj, hmet⟩ := hflat
  have hBsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ' ⊆
      Metric.ball 0 ρ := Metric.closedBall_subset_ball hρρ'
  have hbsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ' ⊆
      Metric.ball 0 ρ := Metric.ball_subset_ball hρρ'.le
  have hK : IsCompact (e '' Metric.closedBall 0 ρ') :=
    (isCompact_closedBall 0 ρ').image_of_continuousOn (he.continuousOn.mono hBsub)
  obtain ⟨c', hsl', V, f, hint, hVo, hKV, hf, hfc, hfm⟩ :=
    hW n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim
      (fun c₁ s hs hs0 q => weakBckwdsDevSlabLimitRegularRicciFlat hrows L hξ hD hlim c₁ s hs
        hs0 q) c slim hslim hslI _ hK
  have hball : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ',
      e w ∈ V := fun w hw => hKV ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
  refine ⟨c', f ∘ e, hsl', hint, ⟨hf.comp (he.mono hbsub) hball, ?_, ?_⟩, fun w hw => hfc _
    (hball w hw)⟩
  · intro w hw w' hw' hww
    refine hinj (hbsub hw) (hbsub hw') ?_
    have hc : c.toSpaceTime (e w, ⟨slim, hslim⟩) = c.toSpaceTime (e w', ⟨slim, hslim⟩) := by
      rw [← hfc _ (hball w hw), ← hfc _ (hball w' hw')]
      exact congrArg (fun z => c'.toSpaceTime (z, ⟨slim, hsl'⟩)) hww
    exact congrArg Prod.fst (c.injective_toSpaceTime hc)
  · intro s hs w hw u
    have hde : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓡 c.dim)
        e w :=
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hbsub hw))).mdifferentiableAt (by simp)
    have hdf : MDifferentiableAt (𝓡 c.dim) (𝓡 c'.dim) f (e w) :=
      (hf.contMDiffAt (hVo.mem_nhds (hball w hw))).mdifferentiableAt (by simp)
    rw [mfderiv_comp w hdf hde]
    exact (hfm s hs (e w) (hball w hw)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓡 c.dim) e w u)).trans
      (hmet slim ⟨le_rfl, le_rfl⟩ w (hbsub hw) u)

/-- **(SC) over (B2), (a-2), (B3-b), (B3-c)**, through J230's
`weakBckwdsDevStaticConeFarFlat_of_farLimitChildren`. -/
theorem weakBckwdsDevStaticConeFarFlat_of_worldlineChart
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hW : WeakBckwdsDevSlabLimitWorldlineChartStatement.{u} E)
    (hF : WeakBckwdsDevSlabFarLimitFlatSliceStatement.{u} E)
    (hC : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeFarFlatStatement.{u} E :=
  weakBckwdsDevStaticConeFarFlat_of_farLimitChildren hB2
    (weakBckwdsDevSlabLimitStaticExtension_of_worldlineChart hW) hF hC

end RicciFlow.Bamler.Structure
