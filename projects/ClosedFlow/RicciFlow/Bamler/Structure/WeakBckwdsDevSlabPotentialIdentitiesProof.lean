/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabScalarZeroProof
import RicciFlow.Bamler.Structure.Thm1569RowBracketIntegrableProof
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting

/-! # (Gb-1) and (Gb-2): the bracket and trace identities of the slab limit potential (J660)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone` with
`k = n - 2` in the setting of `Lem_weak_bckwds_pseudo` (l.7165–7181): the soliton identities
(15.70) of the limit potential (l.5585–5586), from Theorem 15.69 (`Thm_limit_from_selfsimilar`,
proof second paragraph, l.5607–5614).

**Where the identities come from (non-circular).** Hypothesis (ii) of `Lem_weak_bckwds_pseudo`
(`(xᵢ, 0)` is `(εᵢ, 1)`-selfsimilar), i.e. the field `WeakBckwdsRowHyps.selfsimilar`
(`IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (ε i) 1 (X i).data.basepoint`), with
`ε i → 0` (`tolerance_tendsto`). Its fields (`AlmostSelfsimilar.lean`):
`IsAlmostSelfsimilar.tensor_error` (`∫∫ τ|Ric + ∇²fᵢ - g/(2τ)|² dν dt ≤ εᵢ` on the band
`[T - εᵢ⁻¹, T - εᵢ]`) and `IsAlmostSelfsimilar.scalar_error` (for every `t` in the band,
`∫ |τ(2Δfᵢ - |∇fᵢ|² + R) + fᵢ - n - Wᵢ| dν_t ≤ εᵢ`, `Wᵢ = 𝒩_{pᵢ,Tᵢ}(1)`).

**The shared slab `C²` convergence (S0)** is already proved in the general `LimitRow` slab
setting, which contains the slab rows (`weakBckwdsDevSlabRows` is `WeakBckwdsRowHyps.limitRow`):
`thm1569ChartSlicePotentialC2_of_densityLimit E thm1569ChartSliceDensityLimit`
(`Thm1569ChartSlicePotentialC2Statement`, row potentials along the chart slice maps of Theorem
9.31 converge in `C²` on compacta of `ℛ*`). The generic "continuous nonnegative weighted defect
with zero integral and positive weight vanishes" step (S1) is the proved
`eq_zero_of_continuous_of_lintegral_ofReal_eq_zero`, and the scalar limit passage
`Thm1569ScalarLimitPassageStatement` (Sc-2) is closed over its single leaf
`Thm1569ScalarChartPullbackStatement` (`thm1569ScalarLimitPassage_of_pullback`), all in the
general `LimitRow` slab setting. So (Gb-1) is the slab instance of the Theorem 15.69 scalar
route, and (Gb-2) its trace analogue.

Proved here:

* `thm1569WindowSetting_of_slabLimit`: every `𝔽`-limit of limit rows with tolerances `→ 0`
  satisfies the window assumptions `Thm1569WindowSetting`
  (`IsLimitRowSlabLimit.exists_setting_restrict`).
* `thm1569RowScalarDefectL1_tendsto_of_anchor`: moving the anchor `wₖ → W` of the row slice
  bracket defects.
* `weakBckwdsDevSlabRowBracketL1_of_children`: (Gb-1a) over (1a-i) and the pole Nash
  convergence (`W = 𝒩_o(1)`).
* `weakBckwdsDevSlabPotentialBracket_of_children`: (Gb-1) over (Gb-1a) and (Sc-2).
* `weakBckwdsDevSlabPotentialTrace_of_children`: (Gb-2) over (Gb-2a) and (Gb-2b).
* `weakBckwdsDevSlabPotentialSelfSimilar_of_leaves` / `_of_rowLeaves`: (G-b) over the leaves
  ((Gb-3) is proved, `weakBckwdsDevSlabScalarZero`).

Children (named `Prop`s):

* (Gb-1a) `WeakBckwdsDevSlabRowBracketL1Statement`: the row slice bracket defects tend to `0`
  along the slab limit for some `W`; closed over (1a-i) `WeakBckwdsRowBracketDefectStatement`
  (row defect against the row anchor `𝒩_{pᵢ,Tᵢ}(1)` tends to `0`, from `scalar_error`) and
  `Thm1569PoleNashConvergenceStatement` (reused verbatim).
* (Gb-2a) `WeakBckwdsRowTraceDefectStatement`: the row space-time trace defects tend to `0`.
* (Gb-2b) `LimitRowTracePassageStatement`: the trace passage to the limit (general `LimitRow`).
* (Sc-2) `Thm1569ScalarLimitPassageStatement`, reused verbatim (shared with Theorem 15.69).

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt` (in statements), `Lem_tdrrm` (g),
SC, SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma,
`Box216BridgeTransport`, `hDevWA`, spine box, `d_s|ℛ = d_g` or time-shift invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## The window assumptions of a slab limit -/

/-- **The window assumptions hold for every `𝔽`-limit of limit rows** with tolerances `→ 0`:
for `a < 0` a tail lives on `(a, 0]`-slabs and the window satisfies `Setting`. -/
theorem thm1569WindowSetting_of_slabLimit [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) : Thm1569WindowSetting Z φ R C := by
  intro a _
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ a
  exact ⟨N, hN N le_rfl⟩

/-! ## (Gb-1) -/

variable (E) in
/-- **(Gb-1a) The row slice bracket defects tend to `0` along the slab limit.** In the setting
of `WeakBckwdsDevSlabPotentialBracketStatement`, there is `W` such that for every scale
`τ₀ > 0`, along `κ₀`, `∫ |τ₀(2Δfₖ - |∇fₖ|² + R) + fₖ - n - W| dν^k_{T_k - τ₀} → 0`
(`thm1569RowScalarDefectL1`, `fₖ = kernelPotential` of the slab row).

*Source:* Bamler III `Def_almost_self_similar` (`eq_almost_self_similar_2`) for hypothesis (ii)
of `Lem_weak_bckwds_pseudo` (l.7172); Theorem 15.69 proof (l.5607–5611); `Thm_NN_in_limit` (a).
*Why true.* `WeakBckwdsRowHyps.selfsimilar` with `IsAlmostSelfsimilar.scalar_error` at
`t = Tᵢ - τ₀` (in the band `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]` once `εᵢ < min τ₀ τ₀⁻¹`), read through
`selfsimilarScalarError_eq_ofReal_integral`, gives the defect against `Wᵢ = 𝒩_{pᵢ,Tᵢ}(1)`
at most `εᵢ → 0`. Along `κ₀` the poles converge to `o` and `Wᵢ → W = 𝒩_o(1)` (pole Nash
convergence, `Thm1569PoleNashConvergenceStatement` at `τ = 1` for the slab rows); `ν^k` is a
probability measure, so the defect against `W` is at most `εᵢ + |Wᵢ - W| → 0`.
*Model:* `ℝⁿ × ℝ₋`, Gaussian rows: every defect is `0`, `W = 0`.
*Size:* 80–140; split: (1a-i) the row bound against `Wᵢ` from `scalar_error` (40–60), (1a-ii)
`Wᵢ → W` along `κ₀` (the pole Nash convergence, open elsewhere), (1a-iii) the
`εᵢ + |Wᵢ - W|` comparison (30–40, `Thm1569RowBracketIntegrableProof` for integrability). -/
def WeakBckwdsDevSlabRowBracketL1Statement : Prop :=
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
  ∀ (o : Rl.flow.SpaceTime), (o.time : ℝ) = 0 →
  ∃ W : ℝ, ∀ τ₀ : ℝ, 0 < τ₀ →
    Tendsto (fun k => thm1569RowScalarDefectL1 (weakBckwdsDevSlabRows h L hξ hD (κ₀ k)) W τ₀)
      atTop (𝓝 0)

/-- **Moving the anchor of the row slice defect**: if the defects against anchors `wₖ → W`
tend to `0`, so do the defects against `W` (`ν` is a probability measure and
`|b - W| ≤ |b - wₖ| + |wₖ - W|`). -/
theorem thm1569RowScalarDefectL1_tendsto_of_anchor [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {X : ℕ → LimitRow.{u} E Y} (hX : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    {w : ℕ → ℝ} {W τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hw : Tendsto w atTop (𝓝 W))
    (hd : Tendsto (fun k => thm1569RowScalarDefectL1 (X k) (w k) τ₀) atTop (𝓝 0)) :
    Tendsto (fun k => thm1569RowScalarDefectL1 (X k) W τ₀) atTop (𝓝 0) := by
  have hw' : Tendsto (fun k => |w k - W|) atTop (𝓝 0) := by
    simpa using (hw.sub_const W).abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hd.add hw') (Eventually.of_forall fun k =>
      integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [thm1569_eventually_slab hX hτ₀] with k hk
  have hlt : (X k).T - τ₀ < (X k).T := sub_lt_self _ hτ₀
  have hK := (X k).kernel _ _ hlt hk
  have : IsProbabilityMeasure (conjugateKernelMeasure (X k).S.base.metric (X k).K (X k).T
      (X k).p ((X k).T - τ₀)) := hK.isProbabilityMeasure_conjugate le_rfl hlt.le le_rfl _
  have hi0 := (thm1569RowBracketDefect_continuous (X k) W hτ₀ hk).integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure (X k).S.base.metric (X k).K (X k).T (X k).p ((X k).T - τ₀))
    (HasCompactSupport.of_compactSpace _)
  have hi1 :=
    (thm1569RowBracketDefect_continuous (X k) (w k) hτ₀ hk).integrable_of_hasCompactSupport
    (μ :=conjugateKernelMeasure (X k).S.base.metric (X k).K (X k).T (X k).p ((X k).T - τ₀))
    (HasCompactSupport.of_compactSpace _)
  rw [thm1569RowScalarDefectL1_eq_integral, thm1569RowScalarDefectL1_eq_integral]
  calc _ ≤ ∫ x, (thm1569RowBracketDefect (X k) (w k) τ₀ x + |w k - W|)
        ∂conjugateKernelMeasure (X k).S.base.metric (X k).K (X k).T (X k).p ((X k).T - τ₀) :=
        integral_mono hi0 (hi1.add (integrable_const _)) fun x => abs_sub_le _ _ _
    _ = _ := by rw [integral_add hi1 (integrable_const _), integral_const]; simp

variable (E) in
/-- **(1a-i) The row slice bracket defects against the row anchors tend to `0`.** For rows
satisfying (i)–(v) of `Lem_weak_bckwds_pseudo` and windows `D > 1`, for every `τ₀ > 0`, the
defect of the limit row against its own anchor `Wᵢ = 𝒩_{pᵢ,Tᵢ}(1)` tends to `0`.

*Why true.* `WeakBckwdsRowHyps.selfsimilar` with `IsAlmostSelfsimilar.scalar_error` at
`t = Tᵢ - τ₀`, in the band `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]` once `εᵢ < min τ₀ τ₀⁻¹`
(`tolerance_tendsto`); `selfsimilarScalarError_eq_ofReal_integral` turns it into the Bochner
defect, at most `εᵢ → 0` (the limit row has the source row's metric, kernel, pole and anchor;
`selfsimilarScalarError` anchors at `pointedNashEntropy … (T - 1²) T p`). *Model:* Gaussian rows,
`0`. *Size:* 40–70. -/
def WeakBckwdsRowBracketDefectStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (n : ℕ) (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (D ε : ℕ → ℝ) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i),
  ∀ τ₀ : ℝ, 0 < τ₀ →
    Tendsto (fun i => thm1569RowScalarDefectL1 (h.limitRow hD i)
      (pointedNashEntropy (h.limitRow hD i).S.base.metric (h.limitRow hD i).K
        ((h.limitRow hD i).T - 1) (h.limitRow hD i).T (h.limitRow hD i).p) τ₀) atTop (𝓝 0)

/-- **(Gb-1a) over (1a-i) and the pole Nash convergence** (`Thm1569PoleNashConvergenceStatement`
at `τ = 1`, reused verbatim): `W = 𝒩_o(1)`, and the anchor moves by
`thm1569RowScalarDefectL1_tendsto_of_anchor`. -/
theorem weakBckwdsDevSlabRowBracketL1_of_children
    (hrow : WeakBckwdsRowBracketDefectStatement.{u} E)
    (hpole : Thm1569PoleNashConvergenceStatement.{u} E) :
    WeakBckwdsDevSlabRowBracketL1Statement.{u} E := by
  intro _ n _ _ Y X D ε y U ψ h t _ L _ ξ hξ hD κ₀ Rl Cr hlim o ho
  have h' := h.comp (L.strictMono.comp hξ).tendsto_atTop
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    h'.limitRow_tolerance_tendsto hD
  refine ⟨limitPointedNash Rl.flow (Module.finrank ℝ E) o 1, fun τ₀ hτ₀ => ?_⟩
  exact thm1569RowScalarDefectL1_tendsto_of_anchor (htol.comp hlim.1.tendsto_atTop) hτ₀
    (hpole Y (weakBckwdsDevSlabRows h L hξ hD) htol κ₀ Rl Cr hlim
      (thm1569WindowSetting_of_slabLimit htol hlim) o ho 1 one_pos)
    ((hrow n Y _ _ _ _ _ _ h' hD τ₀ hτ₀).comp hlim.1.tendsto_atTop)

/-- **(Gb-1) over (Gb-1a) and the scalar limit passage (Sc-2)** of Theorem 15.69, applied to the
slab rows (their tolerances tend to `0`, and the window assumptions hold). -/
theorem weakBckwdsDevSlabPotentialBracket_of_children
    (hrow : WeakBckwdsDevSlabRowBracketL1Statement.{u} E)
    (hpass : Thm1569ScalarLimitPassageStatement.{u} E) :
    WeakBckwdsDevSlabPotentialBracketStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim o ho
  obtain ⟨W, hW⟩ := hrow n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim o ho
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hEq := hpass Y (weakBckwdsDevSlabRows h L hξ hD) htol κ₀ Rl Cr hlim
    (thm1569WindowSetting_of_slabLimit htol hlim) o ho W hW
  refine ⟨W, fun c _ s hs hs0 p => ?_⟩
  have h1 := hEq c s (thm1569_mem_openTimes hs) (by rw [ho]; exact hs0) p
  rw [ho, zero_sub, hn] at h1
  exact h1

/-! ## (Gb-2) -/

/-- **The space-time trace defect of a limit row** on `[T - τ₁, T - τ₀]`:
`∫∫ (T - t)(R + Δf - n/(2(T - t)))² dν_t dt`, `f = kernelPotential`, `n = dim E`. The integrand
is `(T - t)|tr A|²` for the integrand `(T - t)|A|²`, `A = Ric + ∇²f - g/(2(T - t))`, of
`selfsimilarTensorError`. -/
def limitRowTraceDefect {Y : ℝ} (X : LimitRow.{u} E Y) (τ₀ τ₁ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (X.T - τ₁) (X.T - τ₀), ∫⁻ x, ENNReal.ofReal ((X.T - t) *
      (metricScalarAt (X.S.base.metric t) x +
        laplacian (LeviCivita (X.S.base.metric t)) (X.S.base.metric t)
          (kernelPotential X.S.base.metric X.K t X.T X.p) x -
        (Module.finrank ℝ E : ℝ) / (2 * (X.T - t))) ^ 2)
    ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p t

variable (E) in
/-- **(Gb-2a) The row space-time trace defects tend to `0`.** For rows satisfying (i)–(v) of
`Lem_weak_bckwds_pseudo` and windows `D > 1`, for all `0 < τ₀ < τ₁` the trace defects
`limitRowTraceDefect` of the limit rows on `[Tᵢ - τ₁, Tᵢ - τ₀]` tend to `0`.

*Source:* `Def_almost_self_similar` (`eq_almost_self_similar_1`) for hypothesis (ii) (l.7172).
*Why true.* `WeakBckwdsRowHyps.selfsimilar` with `IsAlmostSelfsimilar.tensor_error`:
`selfsimilarTensorError ≤ εᵢ` on the band `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]`, which contains
`[Tᵢ - τ₁, Tᵢ - τ₀]` once `εᵢ < min τ₀ τ₁⁻¹`; pointwise `(tr A)² ≤ n|A|²_g` (Cauchy–Schwarz in a
`g`-orthonormal frame, `tr A = R + Δf - n/(2τ)`, `Δf = tr ∇²f`); the limit row has the same
metric, kernel, pole and potential as the source row (`timeRestrict`). So the defect is at most
`n εᵢ → 0`. *Model:* Gaussian rows: `0`.
*Size:* 80–120; split: (2a-i) `(tr A)² ≤ n|A|²` for a symmetric `0S` tensor (40–60),
(2a-ii) band inclusion and lintegral comparison (40–60). -/
def WeakBckwdsRowTraceDefectStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (n : ℕ) (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (D ε : ℕ → ℝ) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i),
  ∀ τ₀ τ₁ : ℝ, 0 < τ₀ → τ₀ < τ₁ →
    Tendsto (fun i => limitRowTraceDefect (h.limitRow hD i) τ₀ τ₁) atTop (𝓝 0)

variable (E) in
/-- **(Gb-2b) The trace passage to the limit** (general `LimitRow` slab setting). If along `φ`
the row space-time trace defects on `[T - τ₁, T - τ₀]` tend to `0` for all `0 < τ₀ < τ₁`, then
`R + Δf = n/(2τ)`, `τ = -s`, `f = thm1569Potential R.flow n x₀`, `n = dim E`, at every point of
every regular chart at every relatively open chart time `s < 0`.

*Source:* Theorem 15.69, proof second paragraph, "Passing these properties to the limit"
(l.5612–5613); Bamler II Theorem 9.31 (`Thm_smooth_convergence`, (a)); `Cor_RRstar_RR`
(`ℛ ⊆ ℛ*`, l.5264); Theorem 9.12(f).
*Why true.* As (Sc-2) (`Thm1569ScalarLimitPassageStatement`), in space-time: on a chart region
`(s - δ, s + δ) × Q`, `Q` compact, the glued maps of the proved `limitRowSmoothConvergenceAlong'`
(window from `thm1569WindowSetting_of_slabLimit`) pull back the row metrics and the kernel
densities in `C^∞_loc` (`D.density_joint`, `D.slice_metric`; the potentials as in the proved
`Thm1569ChartSlicePotentialC2Statement`), so Fatou gives
`∫∫ τ(R + Δf - n/(2τ))² K(x₀; ·) dg ds' = 0` there; the integrand is continuous in `(s', q)`
(jointly smooth chart metric and kernel) and `K(x₀; ·) > 0`
(`eq_zero_of_continuous_of_lintegral_ofReal_eq_zero`). A nonempty chart has `c.dim = dim E`.
*Model:* `Δ(|x|²/(4τ)) = n/(2τ)`, `R = 0`.
*Size:* 300–450; split as (Sc-2): (2b-i) space-time chart Fatou over a pull-back comparison
family (as `Thm1569ScalarChartPullbackStatement`), (2b-ii) pointwise from the vanishing
space-time integral (joint continuity of `R + Δf`, 60–100). -/
def LimitRowTracePassageStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
        (∀ τ₀ τ₁ : ℝ, 0 < τ₀ → τ₀ < τ₁ →
          Tendsto (fun k => limitRowTraceDefect (Z (φ k)) τ₀ τ₁) atTop (𝓝 0)) →
        ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s < 0 → ∀ p : c.Carrier,
          metricScalarAt (c.metric s) p +
              laplacian (LeviCivita (c.metric s)) (c.metric s)
                (fun q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
                  (c.toSpaceTime (q, ⟨s, hs.1⟩))) p =
            (Module.finrank ℝ E : ℝ) / (2 * -s)

/-- **(Gb-2) over (Gb-2a) and (Gb-2b)**, applied to the slab rows along `κ₀`. -/
theorem weakBckwdsDevSlabPotentialTrace_of_children
    (hrow : WeakBckwdsRowTraceDefectStatement.{u} E)
    (hpass : LimitRowTracePassageStatement.{u} E) :
    WeakBckwdsDevSlabPotentialTraceStatement.{u} E := by
  intro _ n hn _ Y X D ε y U ψ h t _ L _ ξ hξ hD κ₀ Rl Cr hlim o ho c _ s hs hs0 p
  have h' := h.comp (L.strictMono.comp hξ).tendsto_atTop
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    h'.limitRow_tolerance_tendsto hD
  have h1 := hpass Y (weakBckwdsDevSlabRows h L hξ hD) htol κ₀ Rl Cr hlim
    (thm1569WindowSetting_of_slabLimit htol hlim) o ho
    (fun τ₀ τ₁ h0 h01 => (hrow n Y _ _ _ _ _ _ h' hD τ₀ τ₁ h0 h01).comp
      hlim.1.tendsto_atTop) c s (thm1569_mem_openTimes hs) hs0 p
  rw [hn] at h1
  exact h1

/-! ## (G-b) over the leaves -/

/-- **(G-b) `WeakBckwdsDevSlabPotentialSelfSimilarStatement` over the four leaves** (Gb-1a),
(Sc-2), (Gb-2a), (Gb-2b); (Gb-3) is proved (`weakBckwdsDevSlabScalarZero`). -/
theorem weakBckwdsDevSlabPotentialSelfSimilar_of_leaves
    (hrowB : WeakBckwdsDevSlabRowBracketL1Statement.{u} E)
    (hpassB : Thm1569ScalarLimitPassageStatement.{u} E)
    (hrowT : WeakBckwdsRowTraceDefectStatement.{u} E)
    (hpassT : LimitRowTracePassageStatement.{u} E) :
    WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E :=
  weakBckwdsDevSlabPotentialSelfSimilar_of_bracket_trace
    (weakBckwdsDevSlabPotentialBracket_of_children hrowB hpassB)
    (weakBckwdsDevSlabPotentialTrace_of_children hrowT hpassT)

/-- **(G-b) over the row leaves** (1a-i), the pole Nash convergence, (Sc-2), (Gb-2a), (Gb-2b). -/
theorem weakBckwdsDevSlabPotentialSelfSimilar_of_rowLeaves
    (hrowB : WeakBckwdsRowBracketDefectStatement.{u} E)
    (hpole : Thm1569PoleNashConvergenceStatement.{u} E)
    (hpassB : Thm1569ScalarLimitPassageStatement.{u} E)
    (hrowT : WeakBckwdsRowTraceDefectStatement.{u} E)
    (hpassT : LimitRowTracePassageStatement.{u} E) :
    WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E :=
  weakBckwdsDevSlabPotentialSelfSimilar_of_leaves
    (weakBckwdsDevSlabRowBracketL1_of_children hrowB hpole) hpassB hrowT hpassT

end RicciFlow.Bamler.Structure
