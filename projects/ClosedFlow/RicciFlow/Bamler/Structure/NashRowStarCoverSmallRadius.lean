/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowLimitCurvatureRadiusFloorSplit
import RicciFlow.Bamler.Structure.BoxSweepOne
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-! # `hstar` without child B1: the indicator radius of `ℛ*` (J206 reroute)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_SS_dimension_bound_limit` (a)
(l.4988–4995) with `Prop_cover_sublevel_tdrrm` (l.4931–4945) and `Cl_rrm_RRstar_conv`
(l.4764–4806). Target: `NashRowStarCoverStatement'` (`NashNullAe.lean`).

## Why a reroute

The refuter J206 found no source support for child B1
`NashRowOriginalRadiusSmallScaleUpperStatement'` nor for B1-ii
`NashRowFrequentRadiusLimitCurvatureStatement'`: B1 forbids oscillation of `r_Rm` below `θ`
along the ORIGINAL sequence, while Bamler takes `lim r_Rm = r̃` only along subsequences
(`Lem_tdrrm`, l.4738/4742), and B1-ii asks for FORWARD unscathedness of `P(z; s')` at every
`s' < s`, which `thm924` / `Lem_tdrrm` (g) (l.4751–4760) only give up to some `T* ∈ (0, T']`.

The re-centring `setSliceCoverAt_of_radiusSublevelCover` uses exactly two properties of the radius
`R`: (i) `R = 0` off `ℛ*`, and (ii) the small-scale upper bound `NashRowRadiusSmallScaleUpper`
(the hypothesis of the PROVED B2 `nashRowRadiusSublevelCoverOfUpper'`). Take `R = ⊤` on `ℛ*` and
`0` off it. Then (i) is definitional, and (ii) asks: if `z ∉ ℛ*`, then
`min(limsup r_Rm(X_k), θ) = 0` along every row sequence `X → z`. If not, pick
`0 < s < min(limsup r_Rm(X_k), θ)`; B1-ii♭ gives some `r ∈ (0, s)` with `P(z; r)` unscathed in
`ℛ` and `|Rm| ≤ r⁻²`, B1-iii (`NashRowLimitCurvatureRadiusFloorStatement'`, J201 split) gives
`liminf r_Rm(X_k) ≥ r > 0`, and child A `nashRowLiminfRadiusSmooth'` puts `z` in `ℛ*`.

## Contents

* `NashRowFrequentRadiusSmallLimitCurvatureStatement'` (**B1-ii♭**): B1-ii with its conclusion
  weakened to SOME small `r`.
* `LimitRegularSmallParabolicBallStatement` (**F2**, a property of the limit alone): every point
  of `ℛ` strictly inside the limit times has arbitrarily small two-sided unscathed parabolic
  balls with `|Rm| ≤ r⁻²`.
* `nashRowFrequentRadiusSmallLimitCurvature'_of_F2` (proved): B1-ii♭ from F2; the regularity
  `z ∈ ℛ` comes from `rowRadiusFloorSmooth'` along the frequent subsequence
  (`Setting.comp_strictMono`) and `ℛ*(κ) ⊆ ℛ` (`lemma923_chart_uniform_bounded`).
* `nashRowStarCover'_of_smallLimitCurvature` (proved): `hstar` over CSR`(n, 3)`, B1-ii♭, B1-iii.
* Euclidean `hstar` and box closers `bamStruct_thm_2_16'_of_B1iii`, `bamStruct_thm_2_18_of_B1iii`,
  `bamStruct_thm_2_18e_of_B1iii` (siblings of the `_of_B1` closers of `NashRowStarCoverGlue.lean`)
  and the box-sweep-1 siblings `_of_sweepOne_B1iii`.

## Non-circularity

Neither B1-ii♭ nor F2 mentions `NashRowStarCoverStatement'`; B1-iii's children (J201) do not
either. CSR`(n, 3)` is supplied by `canonicalSplittingRegularityThree_of_spineLeaves`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

/-- **F2: small regular two-sided parabolic balls in the limit** (Bamler II, Definition 9.1 and
Definition 9.6: `ℛ` is a Ricci flow spacetime). In the setting of Section 9.4, let `z ∈ ℛ` (the
regular part of the limit) lie strictly between two limit times. Then for every `s > 0` there is
`r ∈ (0, s)` such that `P(z; r)` is unscathed in `ℛ` and `|Rm| ≤ r⁻²` on it.

*Why true.* Take a product chart `U × J ∋ z` of the atlas of `ℛ`, `J` a relatively open
interval of times containing `t(z)`; since `t(z)` is strictly inside the limit times, `J`
contains `[t(z) - δ, t(z) + δ]` for some `δ > 0`. The slice `ℛ_{t(z)}` is a Riemannian manifold,
so for small `r` the ball `B(z, r)` has compact closure inside `U × {t(z)}`; its points survive
along the chart's `∂_𝔱` lines on `J`, hence on `[t(z) - r², t(z) + r²]` once `r² ≤ δ`. The
closure of `P(z; r)` is then a compact subset of the chart, where `|Rm| ≤ K`; shrinking `r` so
that `K ≤ r⁻²` (and `r < s`) gives the curvature bound, and both properties pass to smaller
`r` with the same chart. Route in the repository: a regular chart `φ` through `z = φ(a, s)` with
`s ∈ φ.openTimes`; for small `ρ`, `(φ.toChartFlow a s).Bounds ρ 0` (small Riemannian balls are
relatively compact, cf. `sliceManifold_isCompact_closure_riemannianBallOf`; `|Rm| ≤ ρ⁻²` by
continuity on the compact closure times the window) and `Icc (s - ρ²) (s + ρ²) ⊆ φ.openTimes`;
then `RegularChart.isUnscathed_of_bounds` and `RegularChart.rmBoundedOn_parabolicBall_of_bounds`
give both clauses at `r = ρ / 2`. Estimated size: 150–250 lines. -/
def LimitRegularSmallParabolicBallStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) (H : ℝ≥0)
    (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial)
    (z : (P none).flow.SpaceTime), z ∈ (P none).flow.regularPart →
    (∃ a ∈ (P none).times, a < (z.time : ℝ)) → (∃ b ∈ (P none).times, (z.time : ℝ) < b) →
    ∀ s : ℝ, 0 < s → ∃ r : ℝ, 0 < r ∧ r < s ∧
      RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z r ∧
        RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' none z r

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **Child B1-ii♭: frequent row curvature scale gives SOME small limit curvature ball**
(`Cl_rrm_RRstar_conv` (a), l.4772–4779, along a subsequence, and Bamler II, Definition 9.1).
B1-ii (`NashRowFrequentRadiusLimitCurvatureStatement'`) with its binders verbatim and its
conclusion weakened from "every `s' < s`" to "some `r ∈ (0, s)`": in the setting of
`NashRowStarCoverStatement'`, let `θ > 0` have its two-sided window
`[t(z) - θ², t(z) + θ²]` strictly inside the limit times, `X → z` within `C` (time-wise on `W`),
`0 < s < θ` and `r_Rm(X_k) > s` for infinitely many `k`. Then `P(z; r)` is unscathed in `ℛ` and
`|Rm| ≤ r⁻²` on it for some `0 < r < s`.

*Why true.* Along the subsequence `κ` of those `k` (`Setting.comp_strictMono`), `r_Rm ≥ s` at
every row point, so `rowRadiusFloorSmooth'` (`Cl_rrm_RRstar_conv` (a) for the reindexed setting)
puts `z` in `ℛ*(κ)`, and `ℛ*(κ) ⊆ ℛ` below the later limit time
(`lemma923_chart_uniform_bounded`, Bamler II, Theorem 9.31). Then F2
(`LimitRegularSmallParabolicBallStatement`) gives the small ball. Unlike B1-ii, no forward
unscathedness at the scale `s` is claimed, so the `T*`-loss of `thm924` (RF-30 l.915–917) does not
arise. Proved below over F2 (`nashRowFrequentRadiusSmallLimitCurvature'_of_F2`, ~40 lines). -/
def NashRowFrequentRadiusSmallLimitCurvatureStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ (z : (P none).flow.SpaceTime) (θ : ℝ), 0 < θ →
    (∃ a ∈ (P none).times, a < (z.time : ℝ) - θ ^ 2) →
    (∃ b ∈ (P none).times, (z.time : ℝ) + θ ^ 2 < b) →
    ∀ X : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X o).time) (fun o => (extend z X o).point) W →
    ∀ s : ℝ, 0 < s → s < θ → (∃ᶠ k in atTop, ENNReal.ofReal s < (ρ k).radius (X k)) →
    ∃ r : ℝ, 0 < r ∧ r < s ∧
      RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z r ∧
        RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' none z r

/-- **B1-ii♭ over F2.** Along a subsequence `κ` with `r_Rm(X_{κ i}) > s` for all `i`,
`rowRadiusFloorSmooth'` in the reindexed setting puts `z` in `ℛ*(κ)`, which lies in `ℛ` below the
later limit time (`lemma923_chart_uniform_bounded`); F2 then gives the small ball. -/
theorem nashRowFrequentRadiusSmallLimitCurvature'_of_F2
    (hF2 : LimitRegularSmallParabolicBallStatement.{u}) :
    NashRowFrequentRadiusSmallLimitCurvatureStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z θ hθ ha hb X hX s hs hsθ hfreq
  obtain ⟨κ, hκ, hκs⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hθ2 : 0 < θ ^ 2 := pow_pos hθ 2
  obtain ⟨a, haI, hza⟩ := ha
  obtain ⟨b, hbI, hzb⟩ := hb
  obtain ⟨T, hT⟩ := hTop
  have hconv : (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map κ)) z (fun i => X (κ i)) o).time)
      (fun o => (extend (P := fun o => P (o.map κ)) z (fun i => X (κ i)) o).point) W :=
    (pointConvergesWithin_congr (extend_comp κ z X) W).mp (hX.comp_strictMono hκ)
  have hlt : ∃ s ∈ I none, ((z : (P none).flow.SpaceTime).time : ℝ) < s :=
    ⟨b, (P none).subset hbI, by linarith⟩
  have hsm := rowRadiusFloorSmooth' (fun o => P (o.map κ)) (C.reindex (Option.map κ)) W
    (hS.comp_strictMono hκ) (fun o => hIn (o.map κ)) τ₀ Y₀ hτ₀ (fun i => ρ (κ i))
    ⟨T, fun i => hT _⟩ (extend (P := fun o => P (o.map κ)) z (fun i => X (κ i))) hlt hconv s hs
    (Eventually.of_forall fun i => (hκs i).le)
  have hreg : z ∈ (P none).flow.regularPart :=
    (lemma923_chart_uniform_bounded (hS.comp_strictMono hκ) _ _ _ z hsm hlt).1
  exact hF2 P C W _ hS hIn z hreg ⟨a, haI, by linarith⟩ ⟨b, hbI, by linarith⟩ s hs

/-- **`hstar` over CSR`(n, 3)`, B1-ii♭ and B1-iii** (the J206 reroute). The radius `R = ⊤` on
`ℛ*`, `0` off it, satisfies the hypothesis of the proved B2: at `z ∉ ℛ*`, a positive
`min(limsup r_Rm(X_k), θ)` would give `s` in between, B1-ii♭ a small `r < s` with the limit
curvature ball, B1-iii `liminf r_Rm(X_k) ≥ r > 0`, and child A `z ∈ ℛ*`. The re-centring with
`η = 1/2 < 3 - 2` then covers `𝒮* = {R = 0}`. -/
theorem nashRowStarCover'_of_smallLimitCurvature
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3)
    (hii : NashRowFrequentRadiusSmallLimitCurvatureStatement'.{u} E)
    (hiii : NashRowLimitCurvatureRadiusFloorStatement'.{u} E) :
    NashRowStarCoverStatement'.{u} E := by
  classical
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop t ht
  have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  let S := smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'
  let R : (P none).flow.SpaceTime → ℝ≥0∞ := fun z => if z ∈ S then ⊤ else 0
  have hR : NashRowRadiusSmallScaleUpper C W ρ R := by
    intro z θ hθ ha hb X hX
    change min _ _ ≤ (if z ∈ S then ⊤ else 0)
    by_cases hz : z ∈ S
    · rw [ite_eq_left hz]
      exact le_top
    · rw [ite_eq_right hz]
      by_contra hne
      apply hz
      have hpos := not_le.1 hne
      obtain ⟨s, -, hs0', hsm⟩ := ENNReal.lt_iff_exists_real_btwn.1 hpos
      have hs0 : 0 < s := ENNReal.ofReal_pos.1 hs0'
      have hsθ : s < θ :=
        (ENNReal.ofReal_lt_ofReal_iff'.1 (lt_of_lt_of_le hsm (min_le_right _ _))).1
      have hfreq : ∃ᶠ k in atTop, ENNReal.ofReal s < (ρ k).radius (X k) :=
        frequently_lt_of_lt_limsup (by isBoundedDefault) (lt_of_lt_of_le hsm (min_le_left _ _))
      obtain ⟨r, hr0, hrs, hun, hcurv⟩ :=
        hii P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z θ hθ ha hb X hX s hs0 hsθ hfreq
      have hfloor := hiii hcsr P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z θ hθ ha hb r hr0 (hrs.trans hsθ)
        hun hcurv X hX
      have hlt : ∃ s ∈ (P none).times, (z.time : ℝ) < s := by
        obtain ⟨b, hb, hzb⟩ := hb
        exact ⟨b, hb, by nlinarith⟩
      exact nashRowLiminfRadiusSmooth' P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hlt X hX
        (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr0) hfloor)
  exact setSliceCoverAt_of_radiusSublevelCover (P none).flow (hS.ordConnected_times none) _ R
    (fun z hz => ite_eq_right hz) t (η := 1 / 2) (by norm_num) (by norm_num)
    (nashRowRadiusSublevelCoverOfUpper' 3 hcsr le_rfl (by omega) P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop R
      hR t ht)

/-- **`hstar` over CSR`(n, 3)`, F2 and B1-iii.** -/
theorem nashRowStarCover'_of_F2
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3)
    (hF2 : LimitRegularSmallParabolicBallStatement.{u})
    (hiii : NashRowLimitCurvatureRadiusFloorStatement'.{u} E) :
    NashRowStarCoverStatement'.{u} E :=
  nashRowStarCover'_of_smallLimitCurvature hcsr
    (nashRowFrequentRadiusSmallLimitCurvature'_of_F2 hF2) hiii

/-- **`hstar` (`E = ℝⁿ`, every `n`) over the spine leaves A, `hDevWA`, B1-ii♭ and B1-iii**;
CSR`(n, 3)` from `canonicalSplittingRegularityThree_of_spineLeaves` (spine leaf C proved). Sibling
of `nashRowStarCover'_euclidean_of_B1`. -/
theorem nashRowStarCover'_euclidean_of_B1iii
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowFrequentRadiusSmallLimitCurvatureStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hiii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowLimitCurvatureRadiusFloorStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)) :=
  fun n _ => nashRowStarCover'_of_smallLimitCurvature
    (canonicalSplittingRegularityThree_of_spineLeaves hA centredForwardCoordinatesGen_spineLeaf
      hDevWA _)
    (hii n) (hiii n)

/-- **ConeALE box #1′ over B1-ii♭ and B1-iii.** Sibling of `bamStruct_thm_2_16'_of_B1`. -/
theorem bamStruct_thm_2_16'_of_B1iii
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowFrequentRadiusSmallLimitCurvatureStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hiii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowLimitCurvatureRadiusFloorStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hvol : ∀ (n : ℕ) [NeZero n], Lem159bSmallSliceVolumeStatement.{0, 0} n)
    (hEnergy : ∀ (n : ℕ) [NeZero n], RowBridgeRicciEnergyStatement n)
    (hFinBridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n)
    (h1560S : ∀ n : ℕ, Thm1560StaticChartStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560X : ∀ n : ℕ, Thm1560CompletionStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hG : Box216BridgeGlobalChartStatement) (hM : Box216BridgeStaticModelStatement)
    (hR : Box216BridgeRegularStarStatement)
    (hFinStar : Box216FiniteStarStatement)
    (h222' : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement')
    (h229b : Box216VolumeBoundsStatement)
    (h229d : Box216ProductTopologyStatement) (hMink : Box216MinkowskiStatement)
    (hRem : ∀ (n : ℕ) [NeZero n], Box216RemovableHeatStatement n)
    (hExt : Box216RegularExtensionStatement) (h246 : Box216Thm246Statement) :
    BamStructBoxes.bamStruct_thm_2_16_Statement' :=
  bamStruct_thm_2_16'_of_sweep''' hA hDevWA
    (nashRowStarCover'_euclidean_of_B1iii hA hDevWA hii hiii) hvol hEnergy hFinBridge h1560S
    h1560X hG hM hR hFinStar h222' h229b h229d hMink hRem hExt h246

/-- **ConeALE box #5 over B1-ii♭ and B1-iii.** Sibling of `bamStruct_thm_2_18_of_B1`. -/
theorem bamStruct_thm_2_18_of_B1iii
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowFrequentRadiusSmallLimitCurvatureStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hiii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowLimitCurvatureRadiusFloorStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hmass : ∀ (n : ℕ) [NeZero n],
      Thm1569BackwardCutoffMassStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMap : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMapStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hPot : ∀ (n : ℕ) [NeZero n],
      Thm1569DilationPotentialStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMeas : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMeasurableStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hKer : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorKernelScalingStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hVol : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorVolumeTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hfin : Box218SolitonFiniteStatement)
    (hstruct : Box218RegularStructureStatement) (hmink : Box218MinkowskiStatement)
    (htan : Box218TangentConeStatement)
    (hnonneg : Box218ScalarNonnegStatement) (hrigid : Box218ConeOfScalarZeroStatement)
    (hchart : Box218OrbifoldChartStatement) (hflat : Box218FlatOfScalarZeroStatement) :
    BamStructBoxes.bamStruct_thm_2_18_Statement :=
  bamStruct_thm_2_18_of_sweep hA hDevWA
    (nashRowStarCover'_euclidean_of_B1iii hA hDevWA hii hiii)
    (fun _ _ => thm1569PoleTopChartRealization _) hT hS hK hP hcut hmass hMap hPot hMeas hKer
    hVol hEnd hfin hstruct hmink htan hnonneg hrigid hchart hflat

/-- **ConeALE box #7 over B1-ii♭ and B1-iii.** Sibling of `bamStruct_thm_2_18e_of_B1`. -/
theorem bamStruct_thm_2_18e_of_B1iii
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowFrequentRadiusSmallLimitCurvatureStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hiii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowLimitCurvatureRadiusFloorStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hmass : ∀ (n : ℕ) [NeZero n],
      Thm1569BackwardCutoffMassStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMap : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMapStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hPot : ∀ (n : ℕ) [NeZero n],
      Thm1569DilationPotentialStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMeas : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMeasurableStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hKer : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorKernelScalingStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hVol : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorVolumeTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hfin : Box218SolitonFiniteStatement)
    (hstruct : Box218RegularStructureStatement) (hmink : Box218MinkowskiStatement)
    (htan : Box218TangentConeStatement)
    (hnonneg : Box218ScalarNonnegStatement) (hrigid : Box218ConeOfScalarZeroStatement)
    (hchart : Box218OrbifoldChartStatement) (hflat : Box218FlatOfScalarZeroStatement)
    (hex : Box218TFExistsStatement) (hTFcone : Box218TFStaticConeStatement)
    (hiso : Box218TFSliceIsoStatement) (hD : TFDiagonalRowsScalarL1Statement)
    (hF : RowScalarL1ScalarFlatStatement) (hSt : Box218ScalarTightStatement) :
    BamStructBoxes.bamStruct_thm_2_18e_Statement :=
  bamStruct_thm_2_18e_of_sweep hA hDevWA
    (nashRowStarCover'_euclidean_of_B1iii hA hDevWA hii hiii)
    (fun _ _ => thm1569PoleTopChartRealization _) hT hS hK hP hcut hmass hMap hPot hMeas hKer
    hVol hEnd hfin hstruct hmink htan hnonneg hrigid hchart hflat hex hTFcone hiso hD hF hSt

/-- **ConeALE box #5 after box sweep 1, over B1-ii♭ and B1-iii.** Sibling of
`bamStruct_thm_2_18_of_sweepOne` (`hmass` from `hCT` and `hGauss`). -/
theorem bamStruct_thm_2_18_of_sweepOne_B1iii
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowFrequentRadiusSmallLimitCurvatureStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hiii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowLimitCurvatureRadiusFloorStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hCT : ∀ (n : ℕ) [NeZero n],
      Thm1569CutoffTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hGauss : ∀ n : ℕ,
      Thm1569LimitGaussianUpperPStarAnyBaseStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hMap : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMapStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hPot : ∀ (n : ℕ) [NeZero n],
      Thm1569DilationPotentialStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMeas : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMeasurableStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hKer : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorKernelScalingStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hVol : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorVolumeTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hfin : Box218SolitonFiniteStatement)
    (hstruct : Box218RegularStructureStatement) (hmink : Box218MinkowskiStatement)
    (htan : Box218TangentConeStatement)
    (hnonneg : Box218ScalarNonnegStatement) (hrigid : Box218ConeOfScalarZeroStatement)
    (hchart : Box218OrbifoldChartStatement) (hflat : Box218FlatOfScalarZeroStatement) :
    BamStructBoxes.bamStruct_thm_2_18_Statement :=
  bamStruct_thm_2_18_of_B1iii hA hDevWA hii hiii hT hS hK hP hcut
    (fun n _ => thm1569BackwardCutoffMass'_of_transportGaussian (hCT n) (hGauss n))
    hMap hPot hMeas hKer hVol hEnd hfin hstruct hmink htan hnonneg hrigid hchart hflat

/-- **ConeALE box #7 after box sweep 1, over B1-ii♭ and B1-iii.** Sibling of
`bamStruct_thm_2_18e_of_sweepOne`. -/
theorem bamStruct_thm_2_18e_of_sweepOne_B1iii
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowFrequentRadiusSmallLimitCurvatureStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hiii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowLimitCurvatureRadiusFloorStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hCT : ∀ (n : ℕ) [NeZero n],
      Thm1569CutoffTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hGauss : ∀ n : ℕ,
      Thm1569LimitGaussianUpperPStarAnyBaseStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hMap : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMapStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hPot : ∀ (n : ℕ) [NeZero n],
      Thm1569DilationPotentialStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMeas : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMeasurableStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hKer : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorKernelScalingStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hVol : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorVolumeTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hfin : Box218SolitonFiniteStatement)
    (hstruct : Box218RegularStructureStatement) (hmink : Box218MinkowskiStatement)
    (htan : Box218TangentConeStatement)
    (hnonneg : Box218ScalarNonnegStatement) (hrigid : Box218ConeOfScalarZeroStatement)
    (hchart : Box218OrbifoldChartStatement) (hflat : Box218FlatOfScalarZeroStatement)
    (hex : Box218TFExistsStatement) (hTFcone : Box218TFStaticConeStatement)
    (hiso : Box218TFSliceIsoStatement) (hD : TFDiagonalRowsScalarL1Statement)
    (hF : RowScalarL1ScalarFlatStatement) (hSt : Box218ScalarTightStatement) :
    BamStructBoxes.bamStruct_thm_2_18e_Statement :=
  bamStruct_thm_2_18e_of_B1iii hA hDevWA hii hiii hT hS hK hP hcut
    (fun n _ => thm1569BackwardCutoffMass'_of_transportGaussian (hCT n) (hGauss n))
    hMap hPot hMeas hKer hVol hEnd hfin hstruct hmink htan hnonneg hrigid hchart hflat hex
    hTFcone hiso hD hF hSt

end RicciFlow.Bamler.Structure
