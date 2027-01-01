/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarPointLimitRegularProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPoleGradEnergyAgeProof

/-! # hsv on the flat region only: consumer analysis and primed closers (job J607)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`), and lines 7262–7277.

**Consumer analysis.** The frozen hsv `WeakBckwdsDevSlabLimitWorldlineSurvivalStatement` is
applied in exactly one proof term, `weakBckwdsDevSlabLimitWorldlineChart_of_survival`
(`WeakBckwdsDevSlabWorldlineChartProof.lean`). Every other closer that binds hsv passes it on
unchanged to that theorem, through `weakBckwdsDevSlabLimitStaticExtension_of_survival` or
`weakBckwdsDevStaticConeFarFlat_of_survival`. The chart statement (a-2) has one consumer,
`weakBckwdsDevSlabLimitStaticExtension_of_worldlineChart`, which uses it only for the compact set
`K = e(B̄(0, ρ'))` of a flat slice region `LimitChartFlatStaticRegion c e ρ s∞ s∞`,
`s∞ ∈ [-131, -1]`, `ρ' < ρ`. So the consumers need survival over `(-132, -1/2)` only for the
points of an open neighbourhood of `K` in the chart: the primed leaf
`WeakBckwdsDevSlabLimitFlatWorldlineSurvivalStatement` (hsv′). It follows from hsv
(`weakBckwdsDevSlabLimitFlatWorldlineSurvival_of_survival`, with `V = univ`).

Proved here:
* `weakBckwdsDevSlabLimitStaticExtension_of_flatSurvival`: (B3-a) from hsv′. This is the flow-box
  glue of `weakBckwdsDevSlabLimitWorldlineChart_of_survival` with the slice set
  `S = c(V, s∞)` in place of `c(M', s∞)`.
* `weakBckwdsDevStaticConeFarPointLimit_of_flatSurvival`: (FP) over hB2, hsv′, hFS, hB3c.
* `weakBckwdsFlatDevelopmentWA_of_flatSurvival`: hDevWA over hB2, hsv′, hFS, hB3c, hKPlo′,
  hKPup, hFCQ, hCy. This is `weakBckwdsFlatDevelopmentWA_of_coordBound` with hsv′ in place of hsv.

**What hsv′ saves.** The flat balls the route uses come from (B3-b) (lines 7262–7277). They lie
at cone radius `≥ A₀ - C - C(n)`, away from the axis, so their points lie in a radial band
`q∞ ≥ q₀ > 0`. The frozen (B3-a) and (B3-b) statements do not record this, so hsv′ still
quantifies over every flat slice ball, including balls through regular axis points (`θ = 2π`).
Flatness at the single time `s∞` gives no time-invariant radius floor. Backward survival still
needs (B-1) and a floor that is invariant under `∂_𝔱`, and the forward exit `T* = r̃²` still
needs such a floor. Off the axis the floor comes from (B-2) and (B-3), and its forward twin.
Survival restricted to the band is therefore the next redesign: it avoids (B-4) and (F1-R) at
`q∞ = 0`.

Guard: no lemma proved through `LemWeakBckwdsPseudo`, (SC), (SCa), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1), (K1-a) or a `CurvBall` lemma is used. There is no `hstar`, no
`NashRowOriginalRadius*`, no Lem_tdrrm (g) constant and no `hessTensorAt`, and
`Box216BridgeTransport` is not imported.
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
open TopologicalSpace (Opens)
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The primed leaf -/

variable (E) in
/-- **(hsv′) Worldlines near a flat slice ball survive over the slab** (Bamler III,
`Lem_weak_bckwds_pseudo`, lines 7186–7199, `ℛ = ℛ_{-1} × ℝ₋`). Along every `𝔽`-limit
`(κ₀, Rl, Cr)` of the slab rows: if a regular chart `c` carries, at a time `s∞ ∈ [-131, -1]`, a
flat slice region `e : B(0, ρ) → M'` (smooth, injective, Euclidean for `g'_{s∞}`), then for every
`0 < ρ' < ρ` some open `V ⊇ e(B̄(0, ρ'))` of `M'` has all its points `c(x, s∞)` surviving until
every time of `(-132, -1/2)` in `ℛ`.

*Why true.* It is the special case of hsv for the points of `V = c(e(B(0, ρ)), s∞)`. That set
is open because `c.dim = dim E` (`limitRow_chart_dim_eq`) and the inverse function theorem
applies. The statement only asks for an open `V`. With `V = univ` it follows from hsv
(`weakBckwdsDevSlabLimitFlatWorldlineSurvival_of_survival`), so it is weaker than hsv. Route
without hsv: flat-point survival (backward (B-1) with a `∂_𝔱`-invariant floor; forward first exit
excluded by (F1-D) and (F-2) once `r̃` has a floor along the worldline). Size: 300–500; split next
into the openness of `c(e(B(0, ρ)), s∞)` and pointwise survival.

*Refute note.* Static `ℝⁿ`: every worldline survives; `V = univ`. Not vacuous: `V` must contain
the nonempty compact set `e(B̄(0, ρ'))`. -/
def WeakBckwdsDevSlabLimitFlatWorldlineSurvivalStatement : Prop :=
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
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart),
  ∀ (c : Rl.flow.RegularChart) (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
    (ρ slim : ℝ) (hslim : slim ∈ c.times), slim ∈ Icc (-131 : ℝ) (-1) →
    LimitChartFlatStaticRegion c e ρ slim slim →
  ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρ →
    ∃ V : Set c.Carrier, IsOpen V ∧ e '' Metric.closedBall 0 ρ' ⊆ V ∧
      ∀ x ∈ V, ∀ p : Rl.flow.regularPart,
        (p : Rl.flow.SpaceTime) = c.toSpaceTime (x, ⟨slim, hslim⟩) →
        Ioo (-132 : ℝ) (-1 / 2) ⊆ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes p

/-- **hsv′ is weaker than hsv**: take `V = univ`. -/
theorem weakBckwdsDevSlabLimitFlatWorldlineSurvival_of_survival
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E) :
    WeakBckwdsDevSlabLimitFlatWorldlineSurvivalStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat c e ρ
    slim hslim hslI _ ρ' _ _
  refine ⟨univ, isOpen_univ, subset_univ _, fun x _ p hp => ?_⟩
  refine hsv n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat p ?_
  rw [hp]
  exact hslI

/-! ## The flow-box glue over an open set of survivors -/

/-- **A static worldline chart over an open set of survivors.** The flow box of
`S = c(V, s∞)` over `(-132, -1/2)`, read through `f = c(·, s∞)` on `V`, is a regular chart
whose metrics pull back to `g_{s∞}` on `V`, provided every regular chart is Ricci flat before
`0`. -/
theorem weakBckwdsDev_worldlineChart_of_survivalOn {Rl : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hT : Rl.times = Iic 0) (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart)
    (hRic : ∀ (c : Rl.flow.RegularChart) (s : ℝ), s ∈ c.times → s < 0 →
      ∀ q, metricRicciAt (c.metric s) q = 0)
    (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times)
    (hslI : slim ∈ Icc (-131 : ℝ) (-1)) (hso : slim ∈ c.openTimes) (V : Set c.Carrier)
    (hVo : IsOpen V) (x₀ : c.Carrier) (hx₀ : x₀ ∈ V)
    (hVs : ∀ x ∈ V, ∀ p : Rl.flow.regularPart,
      (p : Rl.flow.SpaceTime) = c.toSpaceTime (x, ⟨slim, hslim⟩) →
      Ioo (-132 : ℝ) (-1 / 2) ⊆ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes p) :
    ∃ (c' : Rl.flow.RegularChart) (hslim' : slim ∈ c'.times) (f : c.Carrier → c'.Carrier),
      Icc (-131 : ℝ) (-1) ⊆ interior c'.times ∧
      ContMDiffOn (𝓡 c.dim) (𝓡 c'.dim) ∞ f V ∧
      (∀ x ∈ V, c'.toSpaceTime (f x, ⟨slim, hslim'⟩) = c.toSpaceTime (x, ⟨slim, hslim⟩)) ∧
      ∀ s ∈ Icc (-131 : ℝ) (-1), ∀ x ∈ V, ∀ v : TangentSpace (𝓡 c.dim) x,
        (c'.metric s).inner (f x) (mfderiv (𝓡 c.dim) (𝓡 c'.dim) f x v)
            (mfderiv (𝓡 c.dim) (𝓡 c'.dim) f x v) = (c.metric slim).inner x v v := by
  have hJI : Ioo (-132 : ℝ) (-1 / 2) ⊆ Rl.times := fun r hr => by
    rw [hT]; exact mem_Iic.2 (by linarith [hr.2])
  have hJn : ∀ r ∈ Ioo (-132 : ℝ) (-1 / 2), Ioo (-132 : ℝ) (-1 / 2) ∈ 𝓝[Rl.times] r :=
    fun r hr => mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr)
  have hsJ : slim ∈ Ioo (-132 : ℝ) (-1 / 2) := ⟨by linarith [hslI.1], by linarith [hslI.2]⟩
  have hint : Icc (-131 : ℝ) (-1) ⊆ interior (Ioo (-132 : ℝ) (-1 / 2)) := by
    rw [isOpen_Ioo.interior_eq]
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let g := c.toSliceManifold hso rfl
  let S : Opens (SliceManifold Rl.flow slim c.dim) :=
    ⟨g '' V, (c.isOpenEmbedding_toSliceManifold hso rfl).isOpenMap V hVo⟩
  have hsurv : ∀ z ∈ S, Ioo (-132 : ℝ) (-1 / 2) ⊆
      (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes
        (z : Rl.flow.regularPart) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hVs x hx _ rfl
  let c' := RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJn hsurv
  classical
  let f : c.Carrier → S := fun x =>
    if hx : x ∈ V then ⟨g x, x, hx, rfl⟩ else ⟨g x₀, x₀, hx₀, rfl⟩
  have hfv : ∀ x ∈ V, ((f x : S) : SliceManifold Rl.flow slim c.dim) = g x := by
    intro x hx
    simp only [f, hx, ↓reduceDIte]
  have hfs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ f V :=
    (DifferentialGeometry.Manifold.contMDiffOn_subtypeVal_comp_iff S f V).1
      ((c.contMDiff_toSliceManifold hso rfl).contMDiffOn.congr fun x hx => hfv x hx)
  have hDf : ∀ x ∈ V, ∀ v : TangentSpace (𝓡 c.dim) x,
      mfderiv (𝓡 c.dim) (𝓡 c.dim) f x v = mfderiv (𝓡 c.dim) (𝓡 c.dim) g x v := by
    intro x hx v
    have hev : (Subtype.val ∘ f) =ᶠ[𝓝 x] g :=
      Filter.eventually_of_mem (hVo.mem_nhds hx) fun x' hx' => hfv x' hx'
    have h1 : mfderiv (𝓡 c.dim) (𝓡 c.dim) (Subtype.val ∘ f) x v =
        mfderiv (𝓡 c.dim) (𝓡 c.dim) g x v :=
      DFunLike.congr_fun hev.mfderiv_eq v
    rw [mfderiv_comp x
      ((contMDiff_subtype_val (I := 𝓡 c.dim) (n := ∞) (U := S)).mdifferentiableAt (by simp))
      ((hfs.contMDiffAt (hVo.mem_nhds hx)).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply] at h1
    exact h1
  have hRic' : ∀ r ∈ c'.times, ∀ q, metricRicciAt (c'.metric r) q = 0 :=
    fun r hr q => hRic c' r hr (by linarith [(show r ∈ Ioo (-132 : ℝ) (-1 / 2) from hr).2]) q
  refine ⟨c', hsJ, f, hint, hfs, ?_, ?_⟩
  · intro x hx
    refine (RegularChart.toSpaceTime_flowBox_self hI hIn hcompat S ordConnected_Ioo hJI hJn hsurv
      hsJ (f x)).trans ?_
    rw [hfv x hx]
    rfl
  · intro s hs x hx v
    have hsc : s ∈ c'.times := (show s ∈ Ioo (-132 : ℝ) (-1 / 2) from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have h1 := regularChart_inner_eq_of_ricci_eq_zero c' isOpen_Ioo hRic' hsc hsJ (f x)
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) f x v) (mfderiv (𝓡 c.dim) (𝓡 c.dim) f x v)
    have h2 := SliceManifold.inner_flowBoxMetric_self hI hIn hcompat S (f x)
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) f x v) (mfderiv (𝓡 c.dim) (𝓡 c.dim) f x v)
    have h3 := c.inner_sliceMetric_toSliceManifold hso rfl x v v
    rw [← hDf x hx] at h3
    have key : ∀ p : SliceManifold Rl.flow slim c.dim, p = g x →
        ∀ w w' : EuclideanSpace ℝ (Fin c.dim),
          (SliceManifold.metric Rl.flow slim c.dim).inner p w w' =
            (SliceManifold.metric Rl.flow slim c.dim).inner (g x) w w' := by
      rintro p rfl w w'
      rfl
    exact h1.trans (h2.trans ((key _ (hfv x hx) _ _).trans h3))

/-! ## The consumers over hsv′ -/

/-- **(B3-a) over hsv′.** hsv′ gives an open `V ⊇ e(B̄(0, ρ'))` of survivors; `s∞` is a relatively
open chart time by the proved (a-2-i) at `e 0`; the flow box over `c(V, s∞)` is the static chart
`c'`, and `e' = f ∘ e` as in `weakBckwdsDevSlabLimitStaticExtension_of_worldlineChart`. -/
theorem weakBckwdsDevSlabLimitStaticExtension_of_flatSurvival
    (hfs : WeakBckwdsDevSlabLimitFlatWorldlineSurvivalStatement.{u} E) :
    WeakBckwdsDevSlabLimitStaticExtensionStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim c e ρ slim hslim hslI
    hflat ρ' hρ' hρρ'
  have hT : Rl.times = Iic 0 := hlim.2.1
  have hI : Rl.times.OrdConnected := by rw [hT]; exact ordConnected_Iic
  have hIn : Rl.times.Nontrivial := by
    rw [hT]; exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  have hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  obtain ⟨V, hVo, hKV, hVs⟩ := hfs n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim
    hI hIn hcompat c e ρ slim hslim hslI hflat ρ' hρ' hρρ'
  have h0 : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∈ Metric.closedBall 0 ρ' :=
    Metric.mem_closedBall_self hρ'.le
  have hso : slim ∈ c.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c (e 0, ⟨slim, hslim⟩)
      (weakBckwdsDevSlabLimitChartRegular n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl
        Cr hlim c slim hslim hslI (e 0))
  obtain ⟨c', hsl', f, hint, hf, hfc, hfm⟩ :=
    weakBckwdsDev_worldlineChart_of_survivalOn hT hI hIn hcompat
      (fun c₁ s hs hs0 q => weakBckwdsDevSlabLimitRegularRicciFlat hrows L hξ hD hlim c₁ s hs
        hs0 q) c slim hslim hslI hso V hVo (e 0) (hKV ⟨0, h0, rfl⟩) hVs
  obtain ⟨he, hinj, hmet⟩ := hflat
  have hbsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ' ⊆
      Metric.ball 0 ρ := Metric.ball_subset_ball hρρ'.le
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

/-- **(FP) over hB2, hsv′, hFS (b-1′), hB3c.** As
`weakBckwdsDevStaticConeFarPointLimit_of_regularBall'`, with (B3-a) from hsv′. -/
theorem weakBckwdsDevStaticConeFarPointLimit_of_flatSurvival
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hfs : WeakBckwdsDevSlabLimitFlatWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E :=
  weakBckwdsDevStaticConeFarPointLimit_of_slabLimit
    (weakBckwdsDevSlabLimit_of_flatRegion hB2
      (weakBckwdsDevSlabFarLimitFlatRegion_of_children
        (weakBckwdsDevSlabLimitStaticExtension_of_flatSurvival hfs)
        (weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall' hFS) hB3c))

/-- **hDevWA over hsv′ in place of hsv: seven open binders** (hB2, hsv′, hFS, hB3c, hKPlo′,
hKPup, hCy). The body of `weakBckwdsFlatDevelopmentWA_of_regularBall'` with (SC) from (B3-a) over
hsv′, `hpt` from `limitRowLaplacianReadEqFormula`, hFCQ from
`weakBckwdsDevStaticConeFarPoleSecondMoment` (J558), and hSC, hFarCoord from (CB-y) through (FP)
over hsv′ (the closers of `weakBckwdsFlatDevelopmentWA_of_coordBound`). -/
theorem weakBckwdsFlatDevelopmentWA_of_flatSurvival
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hfs : WeakBckwdsDevSlabLimitFlatWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hCy : WeakBckwdsDevFarCentreCoordBoundStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  let hFCQ := weakBckwdsDevStaticConeFarPoleSecondMoment (E := E)
  let e12 := weakBckwdsDevFarCentreEarlyChart_of_coordBound hCy
    (weakBckwdsDevStaticConeFarPointLimit_of_flatSurvival hB2 hfs hFS hB3c)
  let hSC := weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart e12
  let hFarCoord := weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv_lipI
    (weakBckwdsDevFarWorldlineCurv_of_farEarlyChart
      (weakBckwdsDevNoExpansionFarEarlyChart_of_centreChart e12))
    RicciFlow.Analysis.Manifold.riemannianLocalLipOfGradBound
  let hJ := weakBckwdsDevRowLocalJetBoundC3'_of_readEq (limitRowLaplacianReadEqFormula (E := E))
  let hR := limitRowScalarJetOnCompact_of_chartBall (limitRowScalarJetChartBall (E := E))
  let fc := weakBckwdsDevStaticConeFarCoord_of_secondMoment hFCQ
  let sc := weakBckwdsDevStaticConeFarFlat_of_farLimitChildren hB2
    (weakBckwdsDevSlabLimitStaticExtension_of_flatSurvival hfs)
    (weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall' hFS) hB3c
  let fx := weakBckwdsDevStaticConeFarKernel_of_children
    (weakBckwdsDevStaticConeFarKernelPersist_of_children' hKPlo' hKPup fc) fc
  let lip := weakBckwdsDevRowSliceLocalLip'_of_jet
    ⟨weakBckwdsDevRowSliceAtomJetScalar'_of_children hR.1 hR.2, hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩
  weakBckwdsFlatDevelopmentWA_of_sweepSlab_of_capture'
    (weakBckwdsDevWideSlabWorldlineChart_of_children
      (weakBckwdsDevWideSlabWorldlinePoint_of_staticCone fx)
      (weakBckwdsDevWideSlabFarChart_of_staticCone sc))
    (weakBckwdsDevWideSlabCentreDrift_of_children
      (weakBckwdsDevWideSlabCentreCurv_of_staticCone sc fx) weakBckwdsDevWideSlabRowDrift)
    hSC
    (weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall
      (weakBckwdsDevFarKernelMassBall_of_children
        (weakBckwdsDevFarKernelFlatBall_of_staticCone sc fx) weakBckwdsDevFarPStarContainment))
    hFarCoord lip.1 lip.2.1 lip.2.2 limitRowBackwardBallVolumeFloor
    weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'
    weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular'

end RicciFlow.Bamler.Structure
