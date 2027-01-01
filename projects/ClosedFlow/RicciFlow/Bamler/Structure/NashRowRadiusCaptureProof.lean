/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowLimitCurvatureRadiusFloorProof
import RicciFlow.Bamler.Structure.NashSupportRowPrimeChart

/-! # iii-b: the row realization b2 proved, the capture b1 split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4794–4806);
Bamler I, Definition 10.1; Bamler II, Theorem 9.31. Children of
`nashRowStarRadiusCapture'_of_children` (`NashRowLimitCurvatureRadiusFloorProof.lean`).

* **b2** `NashSupportRowRadiusOfRegularStatement'` is proved (`nashSupportRowRadiusOfRegular'`):
  the chart of the closed row flow over `(t - s², t + s²)` (built as in
  `NashSupportRow'.exists_refChart`) is in the atlas of the regular part, has constant
  worldlines and the row metric read in `ℝ^n`, so the bound `|Rm| ≤ s⁻²` on `P(x; s)` is the
  bound of Bamler I Definition 10.1 at every radius `s' < s`
  (`NashSupportRow'.isCurvatureRadius_of_rmBoundedOn_of_eq`); the unscathed hypothesis is not
  needed.
* **b1** `NashRowStarRegularCaptureStatement'` is closed over two general-setting children
  (no Nash rows): `RegularStarUnscathedCaptureStatement` and
  `RegularStarCurvatureCaptureStatement` (`nashRowStarRegularCapture'_of_children`).
* Corollaries: iii-b over b1's children (`nashRowStarRadiusCapture'_of_regularCapture`) and
  B1-iii over iii-a and b1's children
  (`nashRowLimitCurvatureRadiusFloor'_of_subseqStar_regularCapture`).

Not used: `NashRowStarCoverStatement'`, `NashTransferCoreStatement'` and its consumers,
B / B1 / B1-ii, `Lem_tdrrm` (g).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

namespace NashSupportRow'

variable {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}

/-- **Regular curvature bounds of the restricted support pair give admissible row radii.** For
any pair `Q` equal to the restricted support pair of `ρ` and any point map `pt` agreeing with the
inclusion: if `[t(x) - s², t(x) + s²]` lies in the times of `Q` and `|Rm| ≤ s⁻²` on the parabolic
ball `P(x; s)` of the regular part, then every `0 < s' < s` is an admissible curvature radius of
the row at `(pt x, t(x))`. The chart of the closed flow over `(t(x) - s², t(x) + s²)` is in the
atlas of the regular part; its worldlines are constant, so `(σ, y)` lies in `P(x; s)` whenever
`|σ - t(x)| ≤ s'²` and `d_{g_{t(x)}}(pt x, y) < s'`, and its metric is the row metric read in
`ℝ^n`. -/
theorem isCurvatureRadius_of_rmBoundedOn_of_eq (ρ : NashSupportRow'.{u} E τ₀ Y₀ P)
    {Q : MetricFlowPair.{u} I} (hQ : Q = ρ.supportPair) (pt : Q.flow.SpaceTime → ρ.M)
    (hpt : ∀ (z : Q.flow.SpaceTime) (z' : ρ.supportPair.flow.SpaceTime), HEq z z' →
      pt z = z'.point.val)
    (hI : Q.times.OrdConnected) (hIn : Q.times.Nontrivial)
    (hcompat : ∀ φ ψ : Q.flow.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : Q.flow.SpaceTime) (hx : x ∈ Q.flow.regularPart) {s s' : ℝ} (hs' : 0 < s')
    (hss : s' < s)
    (hwin : Icc ((x.time : ℝ) - s ^ 2) ((x.time : ℝ) + s ^ 2) ⊆ Q.times)
    (hb : (Q.flow.regularPartSpacetime hI hIn hcompat).RmBoundedOn
      ((Q.flow.regularPartSpacetime hI hIn hcompat).parabolicBall ⟨x, hx⟩ s) (s ^ 2)⁻¹) :
    IsCurvatureRadius ρ.toNashSupportRow.solution (pt x) x.time s' := by
  subst hQ
  have hptx : pt x = x.point.val := hpt x x HEq.rfl
  rw [hptx]
  have hs : 0 < s := hs'.trans hss
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  have hsq : s' ^ 2 < s ^ 2 := by nlinarith
  have hcd : (x.time : ℝ) - s ^ 2 < (x.time : ℝ) + s ^ 2 := by linarith
  have hsub : Icc ((x.time : ℝ) - s ^ 2) ((x.time : ℝ) + s ^ 2) ⊆ ρ.supportPair.times := hwin
  -- The chart of the closed flow over `J' = (t - s², t + s²)` (as in `exists_refChart`).
  let J' : Set ℝ := Ioo ((x.time : ℝ) - s ^ 2) ((x.time : ℝ) + s ^ 2)
  have hJ'o : IsOpen J' := isOpen_Ioo
  have hJ'c : OrdConnected J' := ordConnected_Ioo
  have hJ'P : J' ⊆ I ∩ ρ.D := Ioo_subset_Icc_self.trans hsub
  have hJ's : J' ⊆ ρ.D := hJ'P.trans inter_subset_right
  have hIcc : Icc ((x.time : ℝ) - s ^ 2) ((x.time : ℝ) + s ^ 2) ⊆ ρ.D :=
    hsub.trans inter_subset_right
  have hJ'l : ∀ r ∈ J', ∃ r' ∈ J', r' < r := by
    intro r hr
    exact ⟨((x.time : ℝ) - s ^ 2 + r) / 2, ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩,
      by linarith [hr.1]⟩
  have hflowI := ρ.isRicciFlowOn.mono hIcc
  have hflowE := ρ.isRicciFlowOn.mono hJ's
  have hKE := ρ.isKernel.mono hJ's
  have hflowR := (isRicciFlowOn_modelChanged hcd hflowI).mono
    (Ioo_subset_Icc_self : J' ⊆ Icc ((x.time : ℝ) - s ^ 2) ((x.time : ℝ) + s ^ 2))
  have hKR := (isEvolvingHeatKernelOn_modelChanged (ρ.isKernel.mono hIcc)
      hflowI.metric_local_extension).mono
    (Ioo_subset_Icc_self : J' ⊆ Icc ((x.time : ℝ) - s ^ 2) ((x.time : ℝ) + s ^ 2))
  have hT : IsGreatest ρ.D ρ.top := ρ.isGreatest
  let O := metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
  let ν := O.conjugateHeatKernelOfGreatest hT ρ.pole
  have hdT : (x.time : ℝ) + s ^ 2 ≤ ρ.top := hT.2 (hIcc ⟨hcd.le, le_rfl⟩)
  have hfull : ∀ r : J', (ν.probability ⟨r, hJ's r.2⟩ :
      Measure (O.Slice ⟨r, hJ's r.2⟩)).support = univ := by
    intro r
    have hrT : (⟨r, hJ's r.2⟩ : ρ.D) < ⟨ρ.top, hT.1⟩ :=
      show (r : ℝ) < ρ.top from r.2.2.trans_le hdT
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ _ ⟨ρ.top, hT.1⟩ hrT]
    unfold O metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ hrT
  let iso : FlowIsometry (metricFlowOfRicciFlowOn hJ'c hflowR hKR)
      (ρ.supportPair.flow.restrict hJ'P) :=
    (modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR).trans
      (ofConjugateHeatFlowSupportFlowIsometry ν hJ's hfull).symm
  have hopen : IsOpen (Subtype.val ⁻¹' J' : Set (I ∩ ρ.D : Set ℝ)) :=
    hJ'o.preimage continuous_subtype_val
  have hleft : ∀ r : J', IsLeftAccumulationTime J' r := by
    intro r
    apply MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c r
    obtain ⟨r', hr', hrr⟩ := hJ'l r r.2
    exact ⟨⟨r', hr'⟩, hrr⟩
  let ψ : ρ.supportPair.flow.RegularChart :=
    ((regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry iso
      ).liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hψo : J' ⊆ ψ.openTimes := fun r hr =>
    ⟨hr, mem_nhdsWithin_of_mem_nhds (hJ'o.mem_nhds hr)⟩
  let 𝓢 := ρ.supportPair.flow.regularPartSpacetime hI hIn hcompat
  let φ := ψ.toRegularPartChart
  have hφ : φ ∈ 𝓢.atlas := ⟨ψ, rfl⟩
  have htJ : (x.time : ℝ) ∈ J' := ⟨by linarith, by linarith⟩
  have hxφ : (⟨x, hx⟩ : ρ.supportPair.flow.regularPart) =
      φ ((x.point.val : ModelChanged E ρ.M), ⟨(x.time : ℝ), hψo htJ⟩) := Subtype.ext rfl
  refine ⟨hs', fun σ _ hσt y hy => ?_⟩
  have hσJ : σ ∈ J' := by
    rw [abs_le] at hσt
    exact ⟨by linarith [hσt.1], by linarith [hσt.2]⟩
  let p : φ.Carrier × φ.times := ((y : ModelChanged E ρ.M), ⟨σ, hψo hσJ⟩)
  have hmem : φ p ∈ 𝓢.parabolicBall ⟨x, hx⟩ s := by
    let y' := φ ((y : ModelChanged E ρ.M), ⟨(x.time : ℝ), hψo htJ⟩)
    have hty' : 𝓢.time y' = (x.time : ℝ) := 𝓢.time_chart_apply φ _
    have hdist : 𝓢.sliceEDist (x.time : ℝ) ⟨x, hx⟩ y' < ENNReal.ofReal s := by
      calc 𝓢.sliceEDist (x.time : ℝ) ⟨x, hx⟩ y'
          = 𝓢.sliceEDist (x.time : ℝ)
              (φ ((x.point.val : ModelChanged E ρ.M), ⟨(x.time : ℝ), hψo htJ⟩)) y' := by
            rw [← hxφ]
        _ ≤ riemannianEDistOf (φ.metric (x.time : ℝ)) (x.point.val : ModelChanged E ρ.M)
              (y : ModelChanged E ρ.M) := 𝓢.sliceEDist_le hφ _ _ _ rfl
        _ = riemannianEDistOf (ρ.metric (x.time : ℝ)) x.point.val y :=
            modelChangedMetric_edist (ρ.metric (x.time : ℝ)) _ _
        _ < ENNReal.ofReal s' := hy
        _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hss.le
    classical
    let γ : ℝ → ρ.supportPair.flow.regularPart := fun r =>
      if hr : r ∈ ψ.openTimes then φ ((y : ModelChanged E ρ.M), ⟨r, hr⟩) else ⟨x, hx⟩
    have hγ : ∀ r (hr : r ∈ J'), γ r = φ ((y : ModelChanged E ρ.M), ⟨r, hψo hr⟩) :=
      fun r hr => dite_eq_left_of_eq_true (eq_true (hψo hr))
    refine 𝓢.mem_parabolicNbhd.2 ⟨y', ⟨hty', hdist⟩, σ,
      ⟨by rw [abs_le] at hσt; change (x.time : ℝ) - s ^ 2 ≤ σ; linarith [hσt.1],
        by rw [abs_le] at hσt; change σ ≤ (x.time : ℝ) + s ^ 2; linarith [hσt.2]⟩, ?_⟩
    have hU : uIcc (𝓢.time y') σ ⊆ J' := by
      rw [hty']
      exact hJ'c.uIcc_subset htJ hσJ
    refine ⟨γ, fun r _ => ⟨φ, hφ, (y : ModelChanged E ρ.M), ?_⟩, ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with r' hr'
      exact ⟨hψo (hU hr'), hγ r' (hU hr')⟩
    · rw [hty']
      exact hγ _ htJ
    · exact hγ σ hσJ
  have hbd := hb φ hφ p hmem
  rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at hbd
  have hnorm := curvatureNorm_modelChanged (ρ.metric σ) (y : ModelChanged E ρ.M)
  change RicciFlow.Pseudolocality.curvatureNorm (ρ.metric σ) y ≤ s'⁻¹ ^ 2
  rw [← hnorm, inv_pow]
  exact (show RicciFlow.Pseudolocality.curvatureNorm (modelChangedMetric (ρ.metric σ))
      (y : ModelChanged E ρ.M) ≤ (s ^ 2)⁻¹ from hbd).trans (inv_anti₀ (by positivity) hsq.le)

end NashSupportRow'

/-- **Child b2 is proved**: regular bounds of a support row give its curvature radius (Bamler I,
Definition 10.1). Every `0 < s' < s` is an admissible radius
(`NashSupportRow'.isCurvatureRadius_of_rmBoundedOn_of_eq` with `Q = P_k`, `pt = ρ.point`), and
`ofReal s` is their limit. Only the curvature bound is used. -/
theorem nashSupportRowRadiusOfRegular' : NashSupportRowRadiusOfRegularStatement'.{u} E := by
  intro I P hI hIn hcompat k τ₀ Y₀ ρ x s hs hwin _ hcurv
  obtain ⟨hx, hb⟩ := hcurv
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[<] s) (𝓝 (ENNReal.ofReal s)) :=
    (ENNReal.continuous_ofReal.tendsto s).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with r hr
  exact (ρ.isCurvatureRadius_of_rmBoundedOn_of_eq ρ.realize.1 ρ.point ρ.realize.2 (hI (some k))
    (hIn (some k)) (hcompat (some k)) x hx hr.1 hr.2 hwin hb).le_radius

/-! ## Child b1 over two general-setting children (Bamler II, Theorem 9.31 on `ℛ*`) -/

/-- **b1-U: capture of unscathed row balls**, in a general setting `Setting P C W H` (no Nash
rows). If `P(z; s')` is unscathed in `ℛ^∞` with `|Rm| ≤ s'⁻²` and lies in `ℛ*`, with a limit
time window `(t(z) - θ², t(z) + θ²)`, `s' < θ`, strictly inside the limit times, then for every
`X'_k → z` within `C` and `0 < s'' < s'`, eventually `P(X'_k; s'')` is unscathed in `ℛ^k`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), `RF-30-arxiv-2.tex` l.4794–4806, citing Bamler II
Theorem 9.31 (smooth convergence on `ℛ*`, with (c): `x_k → x_∞ ∈ ℛ*` within `C` iff
`x_k = ψ_k(x'_k)` eventually with `x'_k → x_∞`).

*Why true.* Fix `s'' < s₁ < s'`. `K = cl P(z; s₁)` is compact in the open `P(z; s') ⊆ ℛ*`.
Theorem 9.31 gives time-preserving diffeomorphisms `ψ_k` from a neighbourhood of `K` onto open
subsets of `ℛ^k` with `ψ_k^* g^k → g^∞`, `ψ_k^* ∂_t^k → ∂_t^∞` smoothly on `K`, and
`X'_k = ψ_k(x'_k)` with `x'_k → z`. A `g^k_{t_k}`-path from `X'_k` of length `< s''` pulls back
to a `g^∞`-path of length `< s₁ - o(1)` from `x'_k`, so it cannot leave `ψ_k(K)`: the slice ball
`B(X'_k, s'')` lies in `ψ_k(K)`, with compact closure. The `∂_t^k`-integral curves from it stay
`o(1)`-close to the `∂_t^∞`-worldlines of `K` over `[t_k - s''², t_k + s''²]`, so they survive.

*Size.* 200–300 lines over the convergence charts (`lemma923_chart_uniform_bounded`,
`ConvergenceChart.exists_coords_of_pointConvergesWithin`, `regularClauses_of_bounds`). -/
def RegularStarUnscathedCaptureStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) (H : ℝ≥0)
    (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (z : (P none).flow.SpaceTime) (θ : ℝ), 0 < θ →
    (∃ a ∈ (P none).times, a < (z.time : ℝ) - θ ^ 2) →
    (∃ b ∈ (P none).times, (z.time : ℝ) + θ ^ 2 < b) →
    ∀ s' : ℝ, 0 < s' → s' < θ →
      RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' ⊆
        smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
    ∀ X' : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X' o).time) (fun o => (extend z X' o).point) W →
    ∀ s'' : ℝ, 0 < s'' → s'' < s' →
      ∀ᶠ k in atTop,
        RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' (some k) (X' k) s''

/-- **b1-Rm: capture of the curvature bound on row balls**, in the setting of b1-U: eventually
`|Rm| ≤ s''⁻²` on `P(X'_k; s'')` in `ℛ^k`.

*Source.* As b1-U (Bamler II Theorem 9.31).

*Why true.* With `ψ_k`, `K = cl P(z; s₁)` and `s'' < s₁ < s'` as in b1-U, every point of
`P(X'_k; s'')` is `ψ_k(q)` with `q ∈ K` for large `k` (the containment of b1-U), and
`|Rm_{g^k}|(ψ_k(q)) → |Rm_{g^∞}|(q) ≤ s'⁻² < s''⁻²` uniformly on `K` (`C²` convergence), so the
strict margin gives the bound eventually. In every regular chart of `ℛ^k` the norm is the
intrinsic one (charts are local isometries).

*Size.* 60–100 lines once the containment of b1-U is available (shared lemma). -/
def RegularStarCurvatureCaptureStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) (H : ℝ≥0)
    (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (z : (P none).flow.SpaceTime) (θ : ℝ), 0 < θ →
    (∃ a ∈ (P none).times, a < (z.time : ℝ) - θ ^ 2) →
    (∃ b ∈ (P none).times, (z.time : ℝ) + θ ^ 2 < b) →
    ∀ s' : ℝ, 0 < s' → s' < θ →
      RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' ⊆
        smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
    ∀ X' : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X' o).time) (fun o => (extend z X' o).point) W →
    ∀ s'' : ℝ, 0 < s'' → s'' < s' →
      ∀ᶠ k in atTop,
        RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
          (X' k) s''

/-- **b1 over b1-U and b1-Rm**: the Nash rows, `τ₀`, `Y₀` and the pole-time bound are not used. -/
theorem nashRowStarRegularCapture'_of_children
    (hU : RegularStarUnscathedCaptureStatement.{u})
    (hR : RegularStarCurvatureCaptureStatement.{u}) :
    NashRowStarRegularCaptureStatement'.{u} E := by
  intro I P A C W hS hIn _ _ _ _ _ z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs''
    hs''s'
  exact (hU P C W _ hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s').and
    (hR P C W _ hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s')

/-! ## iii-b and B1-iii -/

/-- **iii-b over b1-U and b1-Rm** (b2 is proved: `nashSupportRowRadiusOfRegular'`). -/
theorem nashRowStarRadiusCapture'_of_regularCapture
    (hU : RegularStarUnscathedCaptureStatement.{u})
    (hR : RegularStarCurvatureCaptureStatement.{u}) :
    NashRowStarRadiusCaptureStatement'.{u} E :=
  nashRowStarRadiusCapture'_of_children (nashRowStarRegularCapture'_of_children hU hR)
    nashSupportRowRadiusOfRegular'

/-- **B1-iii over iii-a, b1-U and b1-Rm**, through J201's closer
`nashRowLimitCurvatureRadiusFloor'_of_children`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_subseqStar_regularCapture
    (hstar : NashRowLimitCurvatureSubseqStarStatement'.{u} E)
    (hU : RegularStarUnscathedCaptureStatement.{u})
    (hR : RegularStarCurvatureCaptureStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_children hstar
    (nashRowStarRadiusCapture'_of_regularCapture hU hR)

end RicciFlow.Bamler.Structure
