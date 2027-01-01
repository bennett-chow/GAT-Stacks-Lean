/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ReproducedTranslationSplit
import RicciFlow.Bamler.Structure.Thm1569TensorSplit

/-! # Theorem 15.69, (15.71): the transported translation law (K-W-TL) at the row level (J715)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof of (15.71), l.5615–5709.

The node `Thm1569TransportedTranslationLawStatement E` (`Thm1569ReproducedTranslationSplit`,
J704) asks, over the window `(a, 0)` with its `Setting` and glued maps `Dg` tied to the
convergence, for a transport `Wt` of `v` (`Thm1569IsTransport`), that the *limit translation
defect* `Λ(p₁) = τ₁ (∂_σ U - ∇f · ∇U)(c₁(p₁, s₁)) + τ₀ ∂_h u''^∞_h(c₁(p₁, s₁))|_{h = s₀}` vanish
(`thm1569LimitTranslationDefect`), `τ = 𝔱(x₀) - (·) = -(·)`.

## Row objects (times in limit coordinates, row time `T + t`, `τ = -t`)

* `thm1569RowPot X t = f_t`: the potential of `ν_{p,T}` at time `T + t` (`kernelPotential`);
* `thm1569RowFlow X w h t = u''_h(·, t) = P_{T+h, T+t} w_h` (`kernelEvolution`);
* `thm1569RowTranslationDefect X w h t = τ(h) ∂_h u''_h + τ(t)(∂_t u''_h - ∇f_t · ∇u''_h)`,
  and its `L¹(dν_{T+t})` norm `thm1569RowTranslationL1` (the left side of
  `eq_diff_i_integral_soliton`);
* `thm1569RowBoxPot X t = □(τ f)` (`∂_t (τ f) - Δ(τ f)`, `sliceLaplacian`), and
  `thm1569RowDuhamelB X w s₀ s₁ = ∫ |∫_{s₀}^{s₁} P_{T+t, T+s₁}(∇□(τf) · ∇u''_{s₀}) dt| dν_{T+s₁}`,
  the `L¹` norm of the Duhamel term of the second error term.

All row quantities are Hessian-free (first derivatives, `deriv` in time, `sliceLaplacian`); the
Hessian part of the first error term is absorbed by Cauchy–Schwarz, Bochner and Perelman's
band defect `thm1569RowTensorDefect` (frame supremum, no `hessTensorAt`).

## The split (children)

* (K-W1) `Thm1569RowTransplantStatement` (l.5617–5625): a row family `wₖ` transported along
  `∂_h - ∇fₖ` (`Thm1569RowTransportFamily`) whose row translation defects, read through `Dg` at
  `c₁(·, s₁)`, converge uniformly near `p₁` to `Λ`;
* (K-W2) `Thm1569RowDuhamelDefectStatement` (l.5626–5648, generic on one row): Duhamel for
  `□ D = 2τ S · ∇²u'' - ∇□(τf) · ∇u''`, `D(·, s₀) = 0`, with the first error term bounded by
  `√(τ₀ · band defect) · √2 G`;
* (K-W3) `Thm1569RowTensorL2Statement` (existing (T-1), `Thm1569TensorSplit`, l.5607–5614):
  the band defects tend to `0` in case (b);
* (K-W4) `Thm1569RowDuhamelClaimStatement` (the Claim, l.5650–5705): the second error term
  tends to `0`;
* (K-W5) `Thm1569TranslationLawLimitPassageStatement` (l.5707–5709): uniform convergence of
  the read defects plus `L¹` vanishing on the rows give `Λ(p₁) = 0`.

## Results

* `thm1569RowTranslationL1_tendsto_zero_of_children`: (K-W2)–(K-W4) give `L¹` vanishing for
  every row transport family;
* `thm1569TransportedTranslationLaw_of_children : Thm1569TransportedTranslationLawStatement E`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The limit translation defect -/

section Limit

variable {I : Set ℝ}

/-- **The limit translation defect at `c₁(q, s₁)`** (TeX l.5707):
`τ₁ (∂_σ U(c₁(q, σ))|_{s₁} - ∇f · ∇U) + τ₀ ∂_h u''^∞_h(c₁(q, s₁))|_{h = s₀}`, with
`U = thm1569ReproducedValue … v`, `u''^∞_h = thm1569TransportedValue … Wt h`,
`τᵢ = 𝔱(x₀) - sᵢ`. The node `Thm1569TransportedTranslationLawStatement` is `Λ(p₁) = 0`. -/
def thm1569LimitTranslationDefect (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c₁ c₀ : F.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ c₁.times) (h₀ : s₀ ∈ c₀.times)
    (v : c₀.Carrier → ℝ) (Wt : ℝ → c₀.Carrier → ℝ) (q : c₁.Carrier) : ℝ :=
  ((x₀.time : ℝ) - s₁) *
      (deriv (fun σ => c₁.chartValue (thm1569ReproducedValue F c₀ h₀ v) σ q) s₁ -
        (c₁.metric s₁).inner q
          (gradientFun (c₁.metric s₁)
            (fun q' => thm1569Potential F n x₀ (c₁.toSpaceTime (q', ⟨s₁, h₁⟩))) q)
          (gradientFun (c₁.metric s₁)
            (fun q' => thm1569ReproducedValue F c₀ h₀ v (c₁.toSpaceTime (q', ⟨s₁, h₁⟩))) q)) +
    ((x₀.time : ℝ) - s₀) *
      deriv (fun h => thm1569TransportedValue F c₀ Wt h (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))) s₀

end Limit

/-! ## Row objects -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Row

variable {Y : ℝ}

/-- The potential `f_t` of `ν_{p,T}` on the row at time `T + t`:
`K(p, T; ·, T + t) = (4π(-t))^{-n/2} e^{-f_t}`. -/
def thm1569RowPot (X : LimitRow.{u} E Y) (t : ℝ) : X.M → ℝ :=
  kernelPotential X.S.base.metric X.K (X.T + t) X.T X.p

/-- The row heat flow `u''_h(·, t) = P_{T+h, T+t} w_h` started at time `T + h` from `w_h`. -/
def thm1569RowFlow (X : LimitRow.{u} E Y) (w : ℝ → X.M → ℝ) (h t : ℝ) (x : X.M) : ℝ :=
  kernelEvolution X.S.base.metric X.K (X.T + h) (w h) (X.T + t) x

/-- **The row translation defect** `τ(h) ∂_h u''_h + τ(t)(∂_t u''_h - ∇f_t · ∇u''_h)` at
`(x, T + t)`, `τ(s) = -s` (TeX l.5620, l.5630). -/
def thm1569RowTranslationDefect (X : LimitRow.{u} E Y) (w : ℝ → X.M → ℝ) (h t : ℝ)
    (x : X.M) : ℝ :=
  (-h) * deriv (fun h' => thm1569RowFlow X w h' t x) h +
    (-t) * (deriv (fun t' => thm1569RowFlow X w h t' x) t -
      (X.S.base.metric (X.T + t)).inner x
        (gradientFun (X.S.base.metric (X.T + t)) (thm1569RowPot X t) x)
        (gradientFun (X.S.base.metric (X.T + t)) (thm1569RowFlow X w h t) x))

/-- The `L¹(dν_{p,T; T+t₁})` norm of the row translation defect at `h`
(left side of `eq_diff_i_integral_soliton`). -/
def thm1569RowTranslationL1 (X : LimitRow.{u} E Y) (w : ℝ → X.M → ℝ) (h t₁ : ℝ) : ℝ :=
  ∫ x, |thm1569RowTranslationDefect X w h t₁ x|
    ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t₁)

/-- `□(τ f) = ∂_t (τ f) - Δ(τ f)` on the row at time `T + t`, `τ = -t`
(so `□(τ f) + n/2 + W = W - w`, `w` Perelman's quantity). -/
def thm1569RowBoxPot (X : LimitRow.{u} E Y) (t : ℝ) (x : X.M) : ℝ :=
  deriv (fun σ => (-σ) * thm1569RowPot X σ x) t -
    sliceLaplacian X.S.base.metric (X.T + t) (fun y => (-t) * thm1569RowPot X t y) x

/-- **The second error term in Duhamel form**: the `L¹(dν_{T+s₁})` norm of
`x ↦ ∫_{s₀}^{s₁} P_{T+t, T+s₁}(∇□(τf) · ∇u''_{s₀}(·, t))(x) dt`
(TeX l.5631–5633, the second term of `eq_diff_i_integral_soliton` before it is integrated
against `ν`). -/
def thm1569RowDuhamelB (X : LimitRow.{u} E Y) (w : ℝ → X.M → ℝ) (s₀ s₁ : ℝ) : ℝ :=
  ∫ x, |∫ t in Ioo s₀ s₁, kernelEvolution X.S.base.metric X.K (X.T + t)
      (fun y => (X.S.base.metric (X.T + t)).inner y
        (gradientFun (X.S.base.metric (X.T + t)) (thm1569RowBoxPot X t) y)
        (gradientFun (X.S.base.metric (X.T + t)) (thm1569RowFlow X w s₀ t) y))
      (X.T + s₁) x|
    ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + s₁)

/-- **A row family transported along `∂_h - ∇f`** for `h ∈ (s₀ - δ, s₀ + δ)` (TeX l.5620 at
`t = h`, the row form of `Thm1569IsTransport`): the window lies in the row kernel window,
`(h, x) ↦ w_h(x)` is jointly smooth, `∂_h w_h = ∇f_h · ∇w_h` (so the row translation defect
vanishes at `t = h`), and `|∇w_h| ≤ G`. -/
def Thm1569RowTransportFamily (X : LimitRow.{u} E Y) (w : ℝ → X.M → ℝ) (s₀ δ G : ℝ) : Prop :=
  0 < δ ∧ 0 ≤ G ∧ splittingStart X.T X.tolerance 1 ≤ X.T + (s₀ - δ) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × X.M => w q.1 q.2)
    (Ioo (s₀ - δ) (s₀ + δ) ×ˢ univ) ∧
  (∀ h ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ x, HasDerivAt (fun σ => w σ x)
    ((X.S.base.metric (X.T + h)).inner x
      (gradientFun (X.S.base.metric (X.T + h)) (thm1569RowPot X h) x)
      (gradientFun (X.S.base.metric (X.T + h)) (w h) x)) h) ∧
  ∀ h ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ x,
    (X.S.base.metric (X.T + h)).inner x (gradientFun (X.S.base.metric (X.T + h)) (w h) x)
      (gradientFun (X.S.base.metric (X.T + h)) (w h) x) ≤ G ^ 2

end Row

/-! ## The children -/

variable (E) in
/-- **Child (K-W2): Duhamel on one row** (TeX l.5626–5648). For a row family transported along
`∂_h - ∇f` near `s₀` and `s₀ < s₁ < 0`, with finite band defect,
`∫ |D(·, s₁)| dν_{T+s₁} ≤ √(τ₀ · B) · √2 G + ‖Duhamel of ∇□(τf) · ∇u''‖_{L¹(ν)}`, `D` the row
translation defect at `h = s₀`, `B = thm1569RowTensorDefect X (-s₁) (-s₀)`, `τ₀ = -s₀`.

*Why true.* `□(τ(s₀) ∂_h u'') = 0` and (TeX display after l.5627)
`□(τ(∂_t - ∇f) u'') = 2τ S · ∇²u'' - ∇□(τf) · ∇u''`, `S = Ric + ∇²f - g/(2τ)`; `D(·, s₀) = 0` by
the transport law (`∂_h u''_h(·, h) = ∂_h w_h - Δw_h`). Duhamel and `|D| ≤ |D_A| + |D_B|`;
reproduction `∫ P_{t, s₁}|ψ| dν_{s₁} = ∫ |ψ| dν_t` bounds `‖D_A‖_{L¹(ν)}` by
`2 ∫∫ τ |S| |∇²u''| dν ≤ 2 (∫∫ τ² |S|²)^{1/2} (∫∫ |∇²u''|²)^{1/2}`;
`τ² ≤ τ₀ τ` gives `∫∫ τ² |S|² ≤ τ₀ B / 2` (`thm1569FrameDefect` = `|S|²`, J698), and Bochner
`d/dt ∫ |∇u''|² dν = -2 ∫ |∇²u''|² dν` gives `∫∫ |∇²u''|² ≤ G²/2`; so `‖D_A‖ ≤ √(τ₀ B) G`.
*Model check:* static Gaussian soliton, `f = |x|²/(4τ)`: `S = 0`, `□(τf) = -n/2 - W`
constant, both sides `0`. Est. 200 (generic row Duhamel + Bochner; reuse
`kernelHeatEnergy_sub_eq_integral_dissipation`). -/
def Thm1569RowDuhamelDefectStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (X : LimitRow.{u} E Y) (w : ℝ → X.M → ℝ)
    (s₀ s₁ δ G : ℝ), s₀ < s₁ → s₁ < 0 → Thm1569RowTransportFamily X w s₀ δ G →
    thm1569RowTensorDefect X (-s₁) (-s₀) ≠ ⊤ →
    thm1569RowTranslationL1 X w s₀ s₁ ≤
      Real.sqrt ((-s₀) * (thm1569RowTensorDefect X (-s₁) (-s₀)).toReal) * (Real.sqrt 2 * G) +
        thm1569RowDuhamelB X w s₀ s₁

variable (E) in
/-- **Child (K-W4): the Claim** (TeX l.5650–5705). In case (b), along `φ`, for any row families
transported along `∂_h - ∇fₖ` near `s₀` with a uniform gradient bound, the `L¹(dν_{T+s₁})` norm
of the Duhamel term of `∇□(τfₖ) · ∇u''ₖ` tends to `0`.

*Why true (route).* `□(τf) + n/2 + W = W - wₖ` (`wₖ` Perelman's quantity, `wₖ ≤ 0`,
`□*(wₖ vₖ) ≤ 0`), `|∇u''| ≤ G` (`□|∇u''|² = -2|∇²u''|² ≤ 0`), `eq_nab_f_4_bound_special` and the
paper's `b`-splitting; the paper integrates the Duhamel term against `ν` (signed). For the
`L¹(ν)` norm, integrate by parts against the kernel weight `K(x; ·)` instead of `dν`:
`∫ K ∇φ · ∇u'' = -∫ φ (K Δu'' + ∇K · ∇u'')`, then reproduction for the first term (the paper's
bound) and, for the second, Cauchy–Schwarz with `∫ |∇ log K(x; ·)|² K(x; ·) dg ≤ n/(2(s₁ - t))`
(Bamler I, integrable in `t`). REFUTE FIRST: the second term needs `L²`-type smallness of
`W - wₖ` (or uniform integrability) beyond the paper's `∫∫ |W - wₖ| → 0`; the paper's display
`eq_diff_i_integral_soliton` puts `L¹(ν)` on the left but only the `ν`-integrated (signed)
second term on the right. *Truth check (not a route):* by Duhamel the term is
`‖D - D_A‖_{L¹(ν)}`, `‖D_A‖ → 0` by (K-W2)/(K-W3); `Dₖ → 0` locally smoothly on `ℛ` (Theorem
15.69 and (K-W1)), and `Dₖ` is uniformly `ν`-integrable (`|∇²u''| ≲ G / r_Rm` at curvature
scale, `∫ r_Rm^{-p} dν ≤ C` for `p < 4`, `|∇f| ∈ L²(ν)`).
*Model check:* Gaussian soliton rows: `wₖ ≡ W`, the term is `0`. Est. 250. -/
def Thm1569RowDuhamelClaimStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        ∀ (s₀ s₁ δ G : ℝ), s₀ < s₁ → s₁ < 0 → ∀ w : ∀ k, ℝ → (Z (φ k)).M → ℝ,
          (∀ᶠ k in atTop, Thm1569RowTransportFamily (Z (φ k)) (w k) s₀ δ G) →
          Tendsto (fun k => thm1569RowDuhamelB (Z (φ k)) (w k) s₀ s₁) atTop (𝓝 0)

variable (E) in
/-- **Child (K-W1): the row transplant of the transport** (TeX l.5617–5625). Same binders as
`Thm1569TransportedTranslationLawStatement`. There are `δ, G` and row families `wₖ`, eventually
transported along `∂_h - ∇fₖ` near `s₀` with `|∇wₖ| ≤ G`, whose row translation defects at
`(s₀, s₁)`, read at `Dg.map k (c₁(q, s₁))`, converge uniformly on a neighbourhood of `p₁` to
the limit translation defect `Λ(q)`.

*Why true.* `wₖ(s₀)` = transplant of `v` through `Dg.map k (c₀(·, s₀))` (smooth, injective,
an open embedding for large `k` near the compact `supp v ⊂ ℛ*`), extended by `0`; `wₖ(h)` its
transport along the complete row field `∇fₖ` (compact row). Local smooth convergence of the
pulled-back metrics, potentials (`Dg.slice_metric`, `joint_smooth`, kernel convergence) and
`time_vector` give `wₖ(h) ∘ Dg.map k → Wt h` in `C^∞` near `supp v`, hence the row heat flows
`u''ₖ_h = P wₖ(h)` converge locally smoothly in `(h, t, x)` to `thm1569TransportedValue … Wt h`
(reproduction `eq_uhpp_uh_K_soliton`), with `u''^∞_{s₀} = U` as `Wt s₀ = v`; the defects are
built from first derivatives and converge uniformly near `p₁`. Est. 250. -/
def Thm1569RowTransplantStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ (a : ℝ) (M : ℕ), a < s₀ → (∀ k, (Z (φ (k + M))).shiftStart < a) →
          Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
            (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
            (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
            (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
          ∀ Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id,
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
            ∃ δ G : ℝ, ∃ w : ∀ k, ℝ → (Z (φ k)).M → ℝ,
              (∀ᶠ k in atTop, Thm1569RowTransportFamily (Z (φ k)) (w k) s₀ δ G) ∧
              ∃ O : Set c₁.Carrier, IsOpen O ∧ p₁ ∈ O ∧
                TendstoUniformlyOn (fun k q => thm1569RowTranslationDefect (Z (φ k)) (w k) s₀ s₁
                    (Dg.map k (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))))
                  (thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
                    (interior_subset h₁) (interior_subset h₀) v Wt) atTop O

variable (E) in
/-- **Child (K-W5): the limit passage** (TeX l.5707–5709). Same binders as
`Thm1569TransportedTranslationLawStatement`. For row families eventually transported near `s₀`
whose read translation defects converge uniformly near `p₁` to `Λ`, if their `L¹(dν_{T+s₁})`
norms tend to `0`, then `Λ(p₁) = 0`.

*Why true.* `Λ` is continuous near `p₁` (chart reads of the smooth kernel against compactly
supported data, `contMDiffOn_regularPartHeatKernel_chartProd`; smooth potential on `ℛ`). If
`|Λ(p₁)| = 2ε > 0`, then `|Λ| ≥ 3ε/2` on a compact neighbourhood `O' ⊂ O` with
`c₁(O', s₁) ⊂ ℛ*` (`ℛ ⊆ ℛ*` at window times), so for large `k` the row defect is `≥ ε` on
`Dg.map k (c₁(O', s₁))` (inside `Dg.domain k`, `exhausts`); these images have
`ν_{T+s₁}`-measure `≥ c > 0` for large `k` (injectivity `injOn`, volume convergence from
`slice_metric`, kernel lower bound from `point_tendsto` and kernel convergence, `K(x₀; ·) > 0`
on `ℛ`), so `L¹ ≥ c ε`, a contradiction. The row defects are continuous (the family is jointly
smooth), so the `L¹` integrals are not junk. *Model check:* Gaussian soliton: `Λ ≡ 0`. Est. 150. -/
def Thm1569TranslationLawLimitPassageStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ (a : ℝ) (M : ℕ), a < s₀ → (∀ k, (Z (φ (k + M))).shiftStart < a) →
          Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
            (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
            (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
            (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
          ∀ Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id,
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
            ∀ (δ G : ℝ) (w : ∀ k, ℝ → (Z (φ k)).M → ℝ),
              (∀ᶠ k in atTop, Thm1569RowTransportFamily (Z (φ k)) (w k) s₀ δ G) →
              (∃ O : Set c₁.Carrier, IsOpen O ∧ p₁ ∈ O ∧
                TendstoUniformlyOn (fun k q => thm1569RowTranslationDefect (Z (φ k)) (w k) s₀ s₁
                    (Dg.map k (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))))
                  (thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
                    (interior_subset h₁) (interior_subset h₀) v Wt) atTop O) →
              Tendsto (fun k => thm1569RowTranslationL1 (Z (φ k)) (w k) s₀ s₁) atTop (𝓝 0) →
              thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
                (interior_subset h₁) (interior_subset h₀) v Wt p₁ = 0

/-! ## The glue -/

/-- **`L¹` vanishing of the row translation defects from (K-W2), (K-W3), (K-W4)**
(TeX l.5707, "Combining … implies that the left-hand side … converges to `0`"). -/
theorem thm1569RowTranslationL1_tendsto_zero_of_children
    (hD : Thm1569RowDuhamelDefectStatement.{u} E)
    (hband : Thm1569RowTensorL2Statement.{u} E)
    (hB : Thm1569RowDuhamelClaimStatement.{u} E) [NeZero (Module.finrank ℝ E)]
    (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hWS : Thm1569WindowSetting Z φ R C)
    (x₀ : R.flow.SpaceTime) (hx₀ : (x₀.time : ℝ) = 0) (W : ℝ) (hCB : Thm1569CaseB E R x₀ W)
    (s₀ s₁ δ G : ℝ) (h01 : s₀ < s₁) (h1 : s₁ < 0) (w : ∀ k, ℝ → (Z (φ k)).M → ℝ)
    (hfam : ∀ᶠ k in atTop, Thm1569RowTransportFamily (Z (φ k)) (w k) s₀ δ G) :
    Tendsto (fun k => thm1569RowTranslationL1 (Z (φ k)) (w k) s₀ s₁) atTop (𝓝 0) := by
  -- (K-W3): the band defects on `[-s₁, -s₀]` tend to `0`
  have hbd : Tendsto (fun k => thm1569RowTensorDefect (Z (φ k)) (-s₁) (-s₀)) atTop (𝓝 0) :=
    hband Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB (-s₁) (-s₀) (by linarith) (by linarith)
  have hbdr : Tendsto (fun k => (thm1569RowTensorDefect (Z (φ k)) (-s₁) (-s₀)).toReal) atTop
      (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbd
    rw [ENNReal.toReal_zero] at h
    exact h
  have hfin : ∀ᶠ k in atTop, thm1569RowTensorDefect (Z (φ k)) (-s₁) (-s₀) < ⊤ :=
    hbd.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  -- the first error term tends to `0`
  have h1e : Tendsto (fun k => Real.sqrt ((-s₀) *
      (thm1569RowTensorDefect (Z (φ k)) (-s₁) (-s₀)).toReal) * (Real.sqrt 2 * G)) atTop
      (𝓝 0) := by
    have hm : Tendsto (fun k => (-s₀) *
        (thm1569RowTensorDefect (Z (φ k)) (-s₁) (-s₀)).toReal) atTop (𝓝 0) := by
      have h := hbdr.const_mul (-s₀)
      rwa [mul_zero] at h
    have hs := (Real.continuous_sqrt.tendsto 0).comp hm
    rw [Real.sqrt_zero] at hs
    have h := hs.mul_const (Real.sqrt 2 * G)
    rwa [zero_mul] at h
  -- (K-W4): the second error term tends to `0`
  have h2e := hB Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB s₀ s₁ δ G h01 h1 w hfam
  -- (K-W2) on each late row, and the squeeze
  have hsum := h1e.add h2e
  rw [zero_add] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · exact Eventually.of_forall fun k => integral_nonneg fun x => abs_nonneg _
  · filter_upwards [hfam, hfin] with k hk hkf
    exact hD Y (Z (φ k)) (w k) s₀ s₁ δ G h01 h1 hk hkf.ne

/-- **(K-W-TL) over (K-W1)–(K-W5).** (K-W1) gives row families `wₖ` transported near `s₀`
whose read defects converge to `Λ` near `p₁`; (K-W2)–(K-W4) give `L¹` vanishing of their
defects; (K-W5) gives `Λ(p₁) = 0`, which is the node. -/
theorem thm1569TransportedTranslationLaw_of_children
    (h1 : Thm1569RowTransplantStatement.{u} E)
    (h2 : Thm1569RowDuhamelDefectStatement.{u} E)
    (h3 : Thm1569RowTensorL2Statement.{u} E)
    (h4 : Thm1569RowDuhamelClaimStatement.{u} E)
    (h5 : Thm1569TranslationLawLimitPassageStatement.{u} E) :
    Thm1569TransportedTranslationLawStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
    a M ha hlt hS hI hIn hcompat Dg Wt hWt
  obtain ⟨δ, G, w, hfam, htied⟩ := h1 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀
    h₁ h₀ h01 h1x p₁ v hv hvc a M ha hlt hS hI hIn hcompat Dg Wt hWt
  have hL1 := thm1569RowTranslationL1_tendsto_zero_of_children h2 h3 h4 Y Z hlim φ R C hZ hWS
    x₀ hx₀ W hCB s₀ s₁ δ G h01 (by rw [hx₀] at h1x; exact h1x) w hfam
  have hΛ := h5 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
    a M ha hlt hS hI hIn hcompat Dg Wt hWt δ G w hfam htied hL1
  unfold thm1569LimitTranslationDefect at hΛ
  exact eq_neg_of_add_eq_zero_left hΛ

end RicciFlow.Bamler.Structure
