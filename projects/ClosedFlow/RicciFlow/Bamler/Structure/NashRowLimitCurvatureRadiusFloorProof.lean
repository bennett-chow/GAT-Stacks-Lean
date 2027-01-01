/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowLimitCurvatureRadiusFloorSplit
import RicciFlow.Bamler.Structure.Lem1527RegularStarProof
import RicciFlow.Bamler.Structure.NashSmallScaleNullAeSubseqProof

/-! # B1-iii (limit curvature bound ⇒ row curvature floor): iii-a closed, iii-b split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_RRstar_conv` (l.4770–4790),
`Cl_rrm_conv_pt` (a) (l.4794–4806), `Thm_NN_in_limit` (l.5245), `Cor_RRstar_RR` (l.5264).
Target: `NashRowLimitCurvatureRadiusFloorStatement'` through J201's closer
`nashRowLimitCurvatureRadiusFloor'_of_children` (iii-a, iii-b).

* **iii-a** (`NashRowLimitCurvatureSubseqStarStatement'`) is proved over the existing primed
  Nash transfer core `NashTransferCoreStatement'` (`Thm_NN_in_limit` (a), (c) along the whole
  sequence; closed over `Lem_tdrrm` (a), (b) and Theorem 15.28(b) at `Δ = 1` by
  `nashTransferCore'_of_radiusChildren`): every point of `P(z; s')` is regular and lies below the
  limit time `b`, so `mem_smoothSet_of_nashTransferCore'` (ε-regularity, Bamler I Theorem 10.2,
  and `rowRadiusFloorSmooth'`) puts it in `ℛ*` of every subsequence; `ψ = id`. No `Lem_tdrrm`
  (g), no `NashRowStarCoverStatement'`, no B / B1 / B1-ii.
* **iii-b** (`NashRowStarRadiusCaptureStatement'`) is closed over two children:
  - `NashRowStarRegularCaptureStatement'` (**b1**, capture in the pairs' regular parts);
  - `NashSupportRowRadiusOfRegularStatement'` (**b2**, the row realization: regular bounds of
    the support pair on a window inside its times give the row curvature radius).
  The closer supplies the time window from `ConvergesWithinOnCompacts` and `t(X'_k) → t(z)`.
* Monotonicity of `RegularUnscathed` / `RegularCurvatureBound` in the radius (J206 request).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal

universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Regular parabolic balls: times and monotonicity in the radius -/

section Mono

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}

/-- **Points of `P(x; r)` in `ℛ^o` are regular, at times at most `t(x) + r²`.** -/
theorem mem_regularPart_and_time_le_of_mem_regularParabolicBall {o : Option ℕ}
    {x y : (P o).flow.SpaceTime} {r : ℝ}
    (hy : y ∈ regularParabolicBall hI hIn hcompat o x r) :
    y ∈ (P o).flow.regularPart ∧ (y.time : ℝ) ≤ (x.time : ℝ) + r ^ 2 := by
  unfold regularParabolicBall at hy
  split_ifs at hy with hx
  · obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨w.2, ?_⟩
    obtain ⟨v, -, t', ht', hsurv⟩ := (regularSpacetime hI hIn hcompat o).mem_parabolicNbhd.1 hw
    have h1 : ((w : (P o).flow.SpaceTime).time : ℝ) = t' := hsurv.time_eq
    have h2 : t' ≤ (x.time : ℝ) + r ^ 2 := ht'.2
    linarith
  · exact absurd hy (notMem_empty y)

/-- Parabolic balls of a Ricci flow spacetime grow with the radius (nonnegative radii). -/
theorem parabolicBall_mono_radius_of_nonneg {J : Set ℝ} {𝓜 : Type u}
    [TopologicalSpace 𝓜] (𝓢 : RicciFlow.Geometry.RicciFlowSpacetime J 𝓜) (x : 𝓜) {r r' : ℝ}
    (h0 : 0 ≤ r') (hle : r' ≤ r) : 𝓢.parabolicBall x r' ⊆ 𝓢.parabolicBall x r := by
  intro w hw
  obtain ⟨v, hv, t', ht', hs⟩ := 𝓢.mem_parabolicNbhd.1 hw
  have hsq : r' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 hle 2
  exact 𝓢.mem_parabolicNbhd.2
    ⟨v, 𝓢.sliceBall_mono x hle hv, t', ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, hs⟩

/-- **`RegularUnscathed` is downward monotone in the radius.** -/
theorem RegularUnscathed.mono_radius {o : Option ℕ} {x : (P o).flow.SpaceTime} {r r' : ℝ}
    (h : RegularUnscathed hI hIn hcompat o x r) (h0 : 0 ≤ r') (hle : r' ≤ r) :
    RegularUnscathed hI hIn hcompat o x r' := by
  obtain ⟨hx, hu⟩ := h
  have hsq : r' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 hle 2
  exact ⟨hx, hu.mono hle hsq hsq⟩

/-- **`RegularCurvatureBound` is downward monotone in the radius** (positive radii). -/
theorem RegularCurvatureBound.mono_radius {o : Option ℕ} {x : (P o).flow.SpaceTime} {r r' : ℝ}
    (h : RegularCurvatureBound hI hIn hcompat o x r) (h0 : 0 < r') (hle : r' ≤ r) :
    RegularCurvatureBound hI hIn hcompat o x r' := by
  obtain ⟨hx, hb⟩ := h
  have hsq : r' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0.le hle 2
  refine ⟨hx, fun φ hφ p hp => ?_⟩
  calc _ ≤ (r ^ 2)⁻¹ := hb φ hφ p
          (parabolicBall_mono_radius_of_nonneg (regularSpacetime hI hIn hcompat o) _ h0.le hle hp)
    _ ≤ (r' ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq

end Mono

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-! ## iii-a over the primed Nash transfer core -/

/-- **iii-a over the primed Nash transfer core.** Take `ψ = id`. A point `y` of `P(z; s')` is
regular with `t(y) ≤ t(z) + s'² < t(z) + θ² < b`, `b` a limit time; along the subsequence `φ`
the standing assumptions hold (`Setting.comp_strictMono`), and `mem_smoothSet_of_nashTransferCore'`
(`Thm_NN_in_limit` (a), (c), ε-regularity and `rowRadiusFloorSmooth'`) puts `y` in `ℛ*(φ)`. -/
theorem nashRowLimitCurvatureSubseqStar'_of_transferCore
    (hcore : NashTransferCoreStatement'.{u} E) :
    NashRowLimitCurvatureSubseqStarStatement'.{u} E := by
  intro _ I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z θ _ _ hb s' hs' hs'θ _ _ φ hφ
  refine ⟨id, strictMono_id, fun y hy => ?_⟩
  obtain ⟨hyR, hyt⟩ := mem_regularPart_and_time_le_of_mem_regularParabolicBall hy
  obtain ⟨b, hbT, hzb⟩ := hb
  obtain ⟨T, hT⟩ := hTop
  have hσ : StrictMono (φ ∘ id) := hφ.comp strictMono_id
  have hsq : s' ^ 2 < θ ^ 2 := by nlinarith
  exact mem_smoothSet_of_nashTransferCore' hcore (fun o => P (o.map (φ ∘ id)))
    (C.reindex (Option.map (φ ∘ id))) W (hS.comp_strictMono hσ) (fun o => hIn (o.map (φ ∘ id)))
    hτ₀ (fun k => ρ ((φ ∘ id) k)) ⟨T, fun k => hT _⟩ y hyR
    ⟨b, (P none).subset hbT, by linarith⟩

/-! ## iii-b over two children -/

variable (E) in
/-- **Child b1: capture of the row regular balls** (`Cl_rrm_conv_pt` (a), l.4794–4806, with
Bamler II Theorem 9.31 on `ℛ*`). In the setting of iii-b (rows with bounded pole times, `θ` with
its two-sided window inside the limit times, `0 < s' < θ`, `P(z; s')` unscathed in `ℛ` with
`|Rm| ≤ s'⁻²` and inside `ℛ*`), for every row sequence `X' → z` within `C` and every
`0 < s'' < s'`, eventually `P(X'_k; s'')` is unscathed in `ℛ^k` with `|Rm| ≤ s''⁻²` there.

*Why true.* Fix `s'' < s₁ < s'`. The closure of `P(z; s₁)` is compact in the open
`P(z; s') ⊆ ℛ*`; Definition 9.20 at its points and Theorem 9.31 give, for large `k`,
diffeomorphisms `ψ_k` from a neighbourhood of it onto open subsets of `ℛ^k`, `C^2`-close to
isometries, with `ψ_k(z_k) = X'_k` up to `o(1)` (`X'_k → z` within `C`). Path lifting in the
slices (the row slices are smooth closed manifolds) puts `P(X'_k; s'')` inside the image, so it
is unscathed, and `|Rm| ≤ s'⁻² < s''⁻²` passes to the rows. Estimated size: 200–300 lines over
the chart realization of Definition 9.20 (`lemma923_chart_uniform_bounded`,
`Lemma923MapRealization`). -/
def NashRowStarRegularCaptureStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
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
        RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' (some k) (X' k) s'' ∧
        RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
          (X' k) s''

variable (E) in
/-- **Child b2: regular bounds of a support row give its curvature radius** (Bamler I,
Definition 10.1, for a row realized as the restricted support pair). If `ρ` is a
restriction-branch row of the `k`-th pair, `s > 0`, the window `[t(x) - s², t(x) + s²]` lies in
the pair's times, and `P(x; s)` is unscathed in `ℛ^k` with `|Rm| ≤ s⁻²` there, then
`r_Rm(x) ≥ s` in the row.

*Why true.* The pair is the support of the conjugate heat kernel of the closed flow
`(ρ.M, ρ.metric)` restricted to the window's times; every point is regular, the regular charts
are isometric to the row metric (Myers–Steenrod), worldlines are the constant curves of
`ρ.M`, and the slice distance is `d_{g_t}`. So `P(x; s)` is
`{(σ, y) : σ ∈ [t - s², t + s²], d_{g_t}(x, y) < s}` (every row time `σ` with `|σ - t| ≤ s²` is in
the window), and the bound is `IsParabolicBoundRadius` at `s` for the row; `curvatureRadius` is the
supremum of admissible radii. Compare the converse direction `rowRadiusFloorSmooth'`
(`NashSupportRow'.exists_rowRegularChart`). Estimated size: 80–150 lines. -/
def NashSupportRowRadiusOfRegularStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o))
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (k : ℕ) (τ₀ Y₀ : ℝ)
    (ρ : NashSupportRow'.{u} E τ₀ Y₀ (P (some k))) (x : (P (some k)).flow.SpaceTime) (s : ℝ),
    0 < s → Icc ((x.time : ℝ) - s ^ 2) ((x.time : ℝ) + s ^ 2) ⊆ (P (some k)).times →
    RegularUnscathed hI hIn hcompat (some k) x s →
    RegularCurvatureBound hI hIn hcompat (some k) x s →
    ENNReal.ofReal s ≤ ρ.radius x

/-- **iii-b over b1 and b2.** With `a < t(z) - θ²` and `t(z) + θ² < b` limit times, `[a, b]` lies
in the row times eventually (`ConvergesWithinOnCompacts`), and `t(X'_k) → t(z)` puts
`[t(X'_k) - s''², t(X'_k) + s''²]` inside `(a, b)` eventually (`s'' < θ`). b1 gives the regular
bounds at `X'_k`, and b2 turns them into `r_Rm(X'_k) ≥ s''`. -/
theorem nashRowStarRadiusCapture'_of_children
    (hcap : NashRowStarRegularCaptureStatement'.{u} E)
    (hrow : NashSupportRowRadiusOfRegularStatement'.{u} E) :
    NashRowStarRadiusCaptureStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs''
    hs''s'
  have hev := hcap P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX'
    s'' hs'' hs''s'
  obtain ⟨a, haT, hza⟩ := ha
  obtain ⟨b, hbT, hzb⟩ := hb
  have hab : Icc a b ⊆ I none :=
    (hS.ordConnected none).out ((P none).subset haT) ((P none).subset hbT)
  have hwin := (hS.converges a b hab).2.1
  have htime : Tendsto (fun k => ((X' k).time : ℝ)) atTop (𝓝 (z.time : ℝ)) := hX'.1
  have hsq : s'' ^ 2 < θ ^ 2 := by nlinarith
  have hlo : ∀ᶠ k in atTop, a + s'' ^ 2 < ((X' k).time : ℝ) :=
    htime.eventually (lt_mem_nhds (show a + s'' ^ 2 < (z.time : ℝ) by linarith))
  have hhi : ∀ᶠ k in atTop, ((X' k).time : ℝ) < b - s'' ^ 2 :=
    htime.eventually (gt_mem_nhds (show (z.time : ℝ) < b - s'' ^ 2 by linarith))
  filter_upwards [hev, hwin, hlo, hhi] with k hk hwk hlk hhk
  refine hrow P hS.ordConnected_times hIn hS.regularPartsCompatible' k τ₀ Y₀ (ρ k) (X' k) s''
    hs'' (fun t ht => ?_) hk.1 hk.2
  rw [show (P (some k)).times = I (some k) from
    (P (some k)).subset.antisymm (hS.fullyDefined (some k))]
  exact hwk.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-! ## B1-iii -/

/-- **B1-iii over the primed Nash transfer core and iii-b**, through J201's closer. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_transferCore
    (hcore : NashTransferCoreStatement'.{u} E) (hcap : NashRowStarRadiusCaptureStatement'.{u} E) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_children
    (nashRowLimitCurvatureSubseqStar'_of_transferCore hcore) hcap

/-- **B1-iii over the J48 children and b1, b2**: `Lem_tdrrm` (a), (b) along a subsequence
(`NashSubseqRadiusStatement'`), Theorem 15.28(b) at `Δ = 1` (`NashRowRadiusNullAeStatement'`),
the capture b1 and the row realization b2. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_radiusChildren
    (h1 : NashSubseqRadiusStatement'.{u} E) (h2 : NashRowRadiusNullAeStatement'.{u} E)
    (hb1 : NashRowStarRegularCaptureStatement'.{u} E)
    (hb2 : NashSupportRowRadiusOfRegularStatement'.{u} E) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_transferCore (nashTransferCore'_of_radiusChildren h1 h2)
    (nashRowStarRadiusCapture'_of_children hb1 hb2)

end RicciFlow.Bamler.Structure
