/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitStaticExtensionProof
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Analysis.Heat.InitialRegularityDischarge
import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype

/-! # (a-2) the static worldline chart of the slab limit: the split (J253)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199 (`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`: the `𝔽`-limit of the almost static rows is static).

J241's (a-2) `WeakBckwdsDevSlabLimitWorldlineChartStatement` is closed here
(`weakBckwdsDevSlabLimitWorldlineChart_of_survival`) over two children:

* **(a-2-i) Bamler III obligation** `WeakBckwdsDevSlabLimitChartRegularStatement`: every chart
  point of the slab limit at a chart time `s∞ ∈ [-131, -1]` is a regular point (the chart time
  is relatively open, `RegularChart.mem_openTimes_of_isRegularPoint`). Earlier chart times exist by
  `H`-concentration (`RegularChart.exists_ne_time_of_isHConcentrated`); later ones need the static
  structure of the limit.
* **(a-2-ii) Bamler III obligation + Bamler II input**
  `WeakBckwdsDevSlabLimitWorldlineSurvivalStatement`: every regular point of the slab limit at
  a time in `[-131, -1]` survives (worldline of `∂_t` inside `ℛ`) until every time of
  `(-132, -1/2)` (`ℛ_{<0} = ℛ_{s∞} × (-∞, 0)`; Bamler II Theorem 9.31 for `∂_t`).

Glue (proved, no rows): with `hcompat` from `H`-concentration (Claim 9.12.1), the open set
`S = c(M', s∞)` of the slice manifold at `s∞` carries Bamler II's flow-box chart
`RegularChart.flowBox` over `J = (-132, -1/2)` (survival is (a-2-ii)); `f = c(·, s∞)`, `V = univ`.
The flow-box metric is static on `J`: it is a regular chart, hence Ricci flat by the (a-1)
hypothesis, so `t ↦ g'_t(v, v)` has derivative `-2 Ric = 0` on the open interval `J`. At the
base time it is the slice metric (`SliceManifold.inner_flowBoxMetric_self`), whose pullback by
`c(·, s∞)` is `g_{s∞}` (`RegularChart.inner_sliceMetric_toSliceManifold`). An empty chart uses
the empty flow box.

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
open TopologicalSpace (Opens)
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The two children -/

variable (E) in
/-- **(a-2-i) Bamler III obligation: chart points at `s∞` are regular** (Bamler III,
`Lem_weak_bckwds_pseudo`, lines 7186–7199). Along every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab
rows, for a regular chart `c` and a chart time `s∞ ∈ [-131, -1]`, every point `c(x, s∞)` is a
regular point of `Rl` (equivalently, for a nonempty chart, `s∞` is a relatively open chart time).

*Why true.* `Rl` is `H`-concentrated, so the open image of `c` contains points of earlier times
(`RegularChart.exists_ne_time_of_isHConcentrated`); the limit is static on `(-∞, 0)` (lines
7186–7199), so every point at `s∞` also has points of later times in its `P*`-balls, and the
image of `c` is a neighbourhood of `c(x, s∞)` in both time directions; a chart through
`c(x, s∞)` over a neighbourhood of `s∞` is then the flow box of (a-2-ii). Size: 150–250.

*Refute note.* Static `ℝⁿ`: every point is regular. Not vacuous: the conclusion is about the
given `c`. -/
def WeakBckwdsDevSlabLimitChartRegularStatement : Prop :=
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
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) → ∀ x : c.Carrier,
      c.toSpaceTime (x, ⟨slim, hslim⟩) ∈ Rl.flow.regularPart

variable (E) in
/-- **(a-2-ii) Bamler III obligation + Bamler II input: regular worldlines survive over the
slab** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7186–7199, `ℛ = ℛ_{-1} × ℝ₋`; Bamler II
Theorem 9.31, `ψₖ^* ∂_t → ∂_t`). Along every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows, in the
regular part `ℛ` of `Rl` (a Ricci flow spacetime for any compatibility witness `hcompat`), every
regular point at a time in `[-131, -1]` survives until every time of `(-132, -1/2)`.

*Why true.* The rows are almost static with tolerance `→ 0` (J117), so the `𝔽`-limit is
invariant under time shifts within `(-∞, 0)` and `ℛ_{<0} = ℛ_{s∞} × (-∞, 0)` with `∂_t` the
time vector (lines 7186–7199); the worldline of `∂_t` through a regular point at `s∞` therefore
stays in `ℛ` over `(-∞, 0) ⊇ (-132, -1/2)`. Size: 250–400 (time-shift invariance of the
limit; transfer to the singular set; worldline extension).

*Refute note.* Static `ℝⁿ`: every worldline survives forever. Not vacuous: `x` is arbitrary
in `ℛ_{[-131, -1]}`. -/
def WeakBckwdsDevSlabLimitWorldlineSurvivalStatement : Prop :=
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
      φ.toRegularPartChart.Compatible χ.toRegularPartChart)
    (x : Rl.flow.regularPart), ((x : Rl.flow.SpaceTime).time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
    Ioo (-132 : ℝ) (-1 / 2) ⊆ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x

/-! ## Generic steps -/

/-- **A Ricci-flat flow-box chart over an open interval is static**: if every chart time is
an interior Ricci-flat time, `g'_r(v, w) = g'_s(v, w)` for all chart times `r, s`. -/
theorem regularChart_inner_eq_of_ricci_eq_zero {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) (hJo : IsOpen c.times)
    (hR : ∀ r ∈ c.times, ∀ q, metricRicciAt (c.metric r) q = 0) {r s : ℝ}
    (hr : r ∈ c.times) (hs : s ∈ c.times) (q : c.Carrier) (v w : TangentSpace (𝓡 c.dim) q) :
    (c.metric r).inner q v w = (c.metric s).inner q v w := by
  have hder : ∀ σ ∈ c.times,
      HasDerivAt (fun r' => (c.metric r').inner q v w) 0 σ := by
    intro σ hσ
    have h1 := c.isRicciFlowOn.hasDerivAt (hJo.interior_eq.symm ▸ hσ) q v w
    rw [← metricRicciAt_apply_eq_ricciTensor, hR σ hσ q] at h1
    simpa using h1
  exact hJo.is_const_of_deriv_eq_zero c.ordConnected_times.isPreconnected
    (fun σ hσ => (hder σ hσ).differentiableAt.differentiableWithinAt)
    (fun σ hσ => (hder σ hσ).deriv) hr hs

/-! ## The glue -/

/-- **(a-2) over (a-2-i), (a-2-ii)**: the flow-box chart over `(-132, -1/2)` of `c(M', s∞)`,
static by the (a-1) hypothesis; `f = c(·, s∞)`, `V = univ`. -/
theorem weakBckwdsDevSlabLimitWorldlineChart_of_survival
    (hreg : WeakBckwdsDevSlabLimitChartRegularStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E) :
    WeakBckwdsDevSlabLimitWorldlineChartStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim hRic c slim hslim hslI
    K _
  have hT : Rl.times = Iic 0 := hlim.2.1
  have hI : Rl.times.OrdConnected := by rw [hT]; exact ordConnected_Iic
  have hIn : Rl.times.Nontrivial := by
    rw [hT]; exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  have hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  have hJI : Ioo (-132 : ℝ) (-1 / 2) ⊆ Rl.times := fun r hr => by
    rw [hT]; exact mem_Iic.2 (by linarith [hr.2])
  have hJn : ∀ r ∈ Ioo (-132 : ℝ) (-1 / 2), Ioo (-132 : ℝ) (-1 / 2) ∈ 𝓝[Rl.times] r :=
    fun r hr => mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr)
  have hsJ : slim ∈ Ioo (-132 : ℝ) (-1 / 2) := ⟨by linarith [hslI.1], by linarith [hslI.2]⟩
  have hint : Icc (-131 : ℝ) (-1) ⊆ interior (Ioo (-132 : ℝ) (-1 / 2)) := by
    rw [isOpen_Ioo.interior_eq]
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  by_cases hso : slim ∈ c.openTimes
  · let S : Opens (SliceManifold Rl.flow slim c.dim) :=
      ⟨range (c.toSliceManifold hso rfl), c.isOpen_range_toSliceManifold hso rfl⟩
    have hsurv : ∀ z ∈ S, Ioo (-132 : ℝ) (-1 / 2) ⊆
        (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes
          (z : Rl.flow.regularPart) := by
      rintro _ ⟨x, rfl⟩
      exact hsv n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat _
        hslI
    let c' := RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJn hsurv
    let f : c.Carrier → S := fun x => ⟨c.toSliceManifold hso rfl x, x, rfl⟩
    have hfs : ContMDiff (𝓡 c.dim) (𝓡 c.dim) ∞ f :=
      (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff S f).1
        (c.contMDiff_toSliceManifold hso rfl)
    have hDf : ∀ (x : c.Carrier) (v : TangentSpace (𝓡 c.dim) x),
        mfderiv (𝓡 c.dim) (𝓡 c.dim) f x v =
          mfderiv (𝓡 c.dim) (𝓡 c.dim) (c.toSliceManifold hso rfl) x v := by
      intro x v
      have hcomp : c.toSliceManifold hso rfl = Subtype.val ∘ f := rfl
      rw [hcomp, mfderiv_comp x
        ((contMDiff_subtype_val (I := 𝓡 c.dim) (n := ∞) (U := S)).mdifferentiableAt (by simp))
        (hfs.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
        mfderiv_subtype_val_apply]
    have hRic' : ∀ r ∈ c'.times, ∀ q, metricRicciAt (c'.metric r) q = 0 :=
      fun r hr q => hRic c' r hr (by linarith [(show r ∈ Ioo (-132 : ℝ) (-1 / 2) from hr).2]) q
    refine ⟨c', hsJ, univ, f, hint, isOpen_univ, subset_univ K, hfs.contMDiffOn, ?_, ?_⟩
    · intro x _
      exact RegularChart.toSpaceTime_flowBox_self hI hIn hcompat S ordConnected_Ioo hJI hJn hsurv
        hsJ (f x)
    · intro s hs x _ v
      have hsc : s ∈ c'.times := (show s ∈ Ioo (-132 : ℝ) (-1 / 2) from
        ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have h1 := regularChart_inner_eq_of_ricci_eq_zero c' isOpen_Ioo hRic' hsc hsJ (f x)
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) f x v) (mfderiv (𝓡 c.dim) (𝓡 c.dim) f x v)
      have h2 := SliceManifold.inner_flowBoxMetric_self hI hIn hcompat S (f x)
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) f x v) (mfderiv (𝓡 c.dim) (𝓡 c.dim) f x v)
      have h3 := c.inner_sliceMetric_toSliceManifold hso rfl x v v
      rw [← hDf] at h3
      exact h1.trans (h2.trans h3)
  · have hemp : IsEmpty c.Carrier := ⟨fun x => hso (RegularChart.mem_openTimes_of_isRegularPoint
      c (x, ⟨slim, hslim⟩) (hreg n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim c
        slim hslim hslI x))⟩
    let S : Opens (SliceManifold Rl.flow slim c.dim) := ⟨∅, isOpen_empty⟩
    have hsurv : ∀ z ∈ S, Ioo (-132 : ℝ) (-1 / 2) ⊆
        (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes
          (z : Rl.flow.regularPart) := fun _ hz => (hz : False).elim
    let c' := RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJn hsurv
    exact ⟨c', hsJ, univ, fun x => (hemp.false x).elim, hint, isOpen_univ, subset_univ K,
      fun x _ => (hemp.false x).elim, fun x _ => (hemp.false x).elim,
      fun _ _ x _ => (hemp.false x).elim⟩

/-- **(B3-a) over (a-2-i), (a-2-ii)**, through J241's
`weakBckwdsDevSlabLimitStaticExtension_of_worldlineChart`. -/
theorem weakBckwdsDevSlabLimitStaticExtension_of_survival
    (hreg : WeakBckwdsDevSlabLimitChartRegularStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E) :
    WeakBckwdsDevSlabLimitStaticExtensionStatement.{u} E :=
  weakBckwdsDevSlabLimitStaticExtension_of_worldlineChart
    (weakBckwdsDevSlabLimitWorldlineChart_of_survival hreg hsv)

/-- **(SC) over (B2), (a-2-i), (a-2-ii), (B3-b), (B3-c)**, through J241's
`weakBckwdsDevStaticConeFarFlat_of_worldlineChart`. -/
theorem weakBckwdsDevStaticConeFarFlat_of_survival
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hreg : WeakBckwdsDevSlabLimitChartRegularStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hF : WeakBckwdsDevSlabFarLimitFlatSliceStatement.{u} E)
    (hC : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeFarFlatStatement.{u} E :=
  weakBckwdsDevStaticConeFarFlat_of_worldlineChart hB2
    (weakBckwdsDevSlabLimitWorldlineChart_of_survival hreg hsv) hF hC

end RicciFlow.Bamler.Structure
