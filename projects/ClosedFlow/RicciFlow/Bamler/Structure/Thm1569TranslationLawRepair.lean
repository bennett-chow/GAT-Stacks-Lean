/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569RowDuhamelClaimCheck

/-! # Theorem 15.69, (15.71): a tested route for (K-W-TL) avoiding the `L¹` display (J736)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof of (15.71),
display `eq_diff_i_integral_soliton` (l.5642–5646), the Claim (l.5650–5705), limit passage
(l.5707–5709). Research note: `project notes
the project notes`.

## Why the signed Claim cannot be used (verdict (b))

On every row, for every family transported along `∂_h - ∇f` (`Thm1569RowTransportFamily`),
`∫ D(·, s₁) dν_{s₁} = 0` EXACTLY: `∫ (Δu - ∇f · ∇u) dν = 0` (drift Laplacian), and
`∂_h ∫ u''_h(·, s₁) dν_{s₁} = ∂_h ∫ w_h dν_h = ∫ (∇f · ∇w_h - Δw_h) dν_h = 0`. With Duhamel
(`D(·, s₀) = 0`, `□D = 2τ S · ∇²u'' - ∇□(τf) · ∇u''`) this gives
`∫∫ ∇□(τf) · ∇u'' dν dt = ∫∫ 2τ S · ∇²u'' dν dt`, so the signed Claim
(`Thm1569RowDuhamelClaimSignedStatement`) is a consequence of the first-term bound
`eq_first_soliton_diff_to_0` and carries no information about `D`. No route through it exists.

## The repaired (tested) route

Test `D` against bounded smooth row functions `ψₖ` with a uniform gradient bound instead of
taking its `L¹` norm:

* (K-W2ᵗ) `Thm1569RowDuhamelTestedDefectStatement` (generic, one row): Duhamel tested by `ψ`;
* (K-W4ᵗ) `Thm1569RowDuhamelTestedClaimStatement`: the tested Duhamel term tends to `0`
  (implied by J715's (K-W4); the open analytic input, see the note);
* (K-W5ᵗ) `Thm1569TranslationLawTestedPassageStatement`: tested vanishing plus uniform
  convergence of the read defects give `Λ(p₁) = 0`;
* (K-W1) and (K-W3) are J715's children unchanged.

`thm1569TransportedTranslationLaw'_of_children` proves the node over these.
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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Tested row quantities -/

section Row

variable {Y : ℝ}

/-- **A row test function at time `T + s₁`**: smooth, `|ψ| ≤ 1`, `|∇ψ|_{g(T+s₁)} ≤ L`. -/
def Thm1569RowTestFn (X : LimitRow.{u} E Y) (s₁ L : ℝ) (ψ : X.M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ x, |ψ x| ≤ 1) ∧
  ∀ x, (X.S.base.metric (X.T + s₁)).inner x (gradientFun (X.S.base.metric (X.T + s₁)) ψ x)
    (gradientFun (X.S.base.metric (X.T + s₁)) ψ x) ≤ L ^ 2

/-- The row translation defect at `h` tested against `ψ`: `∫ ψ D(·, t₁) dν_{T+t₁}`. -/
def thm1569RowTranslationTested (X : LimitRow.{u} E Y) (w : ℝ → X.M → ℝ) (h t₁ : ℝ)
    (ψ : X.M → ℝ) : ℝ :=
  ∫ x, ψ x * thm1569RowTranslationDefect X w h t₁ x
    ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t₁)

/-- **The tested Duhamel term**: `∫ ψ(x) ∫_{s₀}^{s₁} P_{T+t, T+s₁}(∇□(τf) · ∇u''_{s₀}(·, t))(x)
dt dν_{T+s₁}(x)` (J715's `thm1569RowDuhamelB` with `ψ` in place of the absolute value). -/
def thm1569RowDuhamelTested (X : LimitRow.{u} E Y) (w : ℝ → X.M → ℝ) (s₀ s₁ : ℝ)
    (ψ : X.M → ℝ) : ℝ :=
  ∫ x, ψ x * (∫ t in Ioo s₀ s₁, kernelEvolution X.S.base.metric X.K (X.T + t)
      (fun y => (X.S.base.metric (X.T + t)).inner y
        (gradientFun (X.S.base.metric (X.T + t)) (thm1569RowBoxPot X t) y)
        (gradientFun (X.S.base.metric (X.T + t)) (thm1569RowFlow X w s₀ t) y))
      (X.T + s₁) x)
    ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + s₁)

end Row

/-! ## The children -/

variable (E) in
/-- **Child (K-W2ᵗ): tested Duhamel on one row** (TeX l.5626–5648). Binders of J715's (K-W2)
plus a test function `ψ` (`|ψ| ≤ 1`):
`|∫ ψ D(·, s₁) dν| ≤ √(τ₀ · B) · √2 G + |thm1569RowDuhamelTested X w s₀ s₁ ψ|`.

*Why true.* Pointwise Duhamel `D(·, s₁) = D_A - D_B` (J715's (K-W2) route: `D(·, s₀) = 0`,
`□D = 2τ S · ∇²u'' - ∇□(τf) · ∇u''`), so `|∫ ψ D| ≤ ∫ |D_A| + |∫ ψ D_B|` by `|ψ| ≤ 1`, and
`∫ |D_A| dν ≤ √(τ₀ B) √2 G` exactly as in (K-W2) (Cauchy–Schwarz, Bochner, `τ² ≤ τ₀ τ`).
All functions are continuous on the compact row, so the integrals are genuine.
*Model check:* Gaussian rows: `S = 0`, `□(τf)` constant, `D = 0`; both sides `0`. Est. 150-200
(shares the Duhamel identity with (K-W2)). -/
def Thm1569RowDuhamelTestedDefectStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (X : LimitRow.{u} E Y) (w : ℝ → X.M → ℝ)
    (s₀ s₁ δ G L : ℝ) (ψ : X.M → ℝ), s₀ < s₁ → s₁ < 0 → Thm1569RowTransportFamily X w s₀ δ G →
    Thm1569RowTestFn X s₁ L ψ →
    thm1569RowTensorDefect X (-s₁) (-s₀) ≠ ⊤ →
    |thm1569RowTranslationTested X w s₀ s₁ ψ| ≤
      Real.sqrt ((-s₀) * (thm1569RowTensorDefect X (-s₁) (-s₀)).toReal) * (Real.sqrt 2 * G) +
        |thm1569RowDuhamelTested X w s₀ s₁ ψ|

variable (E) in
/-- **Child (K-W4ᵗ): the tested Claim** (TeX l.5650–5705). Binders of (K-W4) plus row test
functions `ψₖ` eventually in `Thm1569RowTestFn _ s₁ L`: the tested Duhamel term tends to `0`.

*Why true.* Implied by J715's (K-W4) (`|∫ ψ X| ≤ ∫ |X|` for `|ψ| ≤ 1`); strictly weaker
(test functions are smooth with a uniform gradient bound). Route (note, §4): the adjoint
flow `σ_t` of `ψ` (`□*(σ v) = 0`, `|σ_t| ≤ 1`, `∫∫ |∇σ|² dν = ½ (∫ ψ² dν_{s₁} - ∫ σ²_{s₀} dν_{s₀})`)
turns the term into `∫∫ σ ∇F · ∇u'' dν`, `F = W - wₖ`; integration by parts gives the source's
two terms with `σ` in place of `1` (bounded as in the source) and `∫∫ F ∇σ · ∇u'' dν`, which
needs the EXTRA input `∫∫ |F| |∇σ|² dν ≤ C` or `‖F‖_{L²(ν dt)} → 0` (J725). Not given by the
source. *Model check:* Gaussian rows: `F ≡ 0`. Est. 300-500 (contains the open input). -/
def Thm1569RowDuhamelTestedClaimStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        ∀ (s₀ s₁ δ G L : ℝ), s₀ < s₁ → s₁ < 0 → ∀ w : ∀ k, ℝ → (Z (φ k)).M → ℝ,
          (∀ᶠ k in atTop, Thm1569RowTransportFamily (Z (φ k)) (w k) s₀ δ G) →
          ∀ ψ : ∀ k, (Z (φ k)).M → ℝ, (∀ᶠ k in atTop, Thm1569RowTestFn (Z (φ k)) s₁ L (ψ k)) →
          Tendsto (fun k => thm1569RowDuhamelTested (Z (φ k)) (w k) s₀ s₁ (ψ k)) atTop (𝓝 0)

variable (E) in
/-- **Child (K-W5ᵗ): the tested limit passage** (TeX l.5707–5709). Binders of J715's (K-W5);
the `L¹` hypothesis is replaced by tested vanishing for every uniformly Lipschitz smooth test
family.

*Why true.* If `Λ(p₁) ≠ 0`, take a smooth bump `β` on the chart near `p₁` with
`|Λ - Λ(p₁)| < |Λ(p₁)|/4` on its support and `β ≥ 1/2` near `p₁` (J725's (K-W5a), continuity),
and `ψₖ := sgn(Λ(p₁)) · β ∘ (Dg.map k ∘ c₁(·, s₁))⁻¹` extended by `0`: smooth for large `k`
(open embedding near the compact support, `injOn`, `exhausts`), `|ψₖ| ≤ 1`, and
`|∇ψₖ| ≤ 2 sup |∇β|` (`slice_metric` convergence). Uniform convergence gives
`ψₖ Dₖ ≥ |Λ(p₁)|/2 · β ≥ 0` on the support, and the images have `ν`-measure bounded below
(J725's (K-W5b) ingredients), so `∫ ψₖ Dₖ dν ≥ c > 0`, a contradiction.
*Model check:* Gaussian soliton: `Λ ≡ 0`. Est. 150-250. -/
def Thm1569TranslationLawTestedPassageStatement : Prop :=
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
              (∀ (L : ℝ) (ψ : ∀ k, (Z (φ k)).M → ℝ),
                (∀ᶠ k in atTop, Thm1569RowTestFn (Z (φ k)) s₁ L (ψ k)) →
                Tendsto (fun k => thm1569RowTranslationTested (Z (φ k)) (w k) s₀ s₁ (ψ k))
                  atTop (𝓝 0)) →
              thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
                (interior_subset h₁) (interior_subset h₀) v Wt p₁ = 0

/-! ## The glue -/

/-- **Tested vanishing of the row translation defects from (K-W2ᵗ), (K-W3), (K-W4ᵗ).** -/
theorem thm1569RowTranslationTested_tendsto_zero_of_children
    (hD : Thm1569RowDuhamelTestedDefectStatement.{u} E)
    (hband : Thm1569RowTensorL2Statement.{u} E)
    (hB : Thm1569RowDuhamelTestedClaimStatement.{u} E) [NeZero (Module.finrank ℝ E)]
    (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hWS : Thm1569WindowSetting Z φ R C)
    (x₀ : R.flow.SpaceTime) (hx₀ : (x₀.time : ℝ) = 0) (W : ℝ) (hCB : Thm1569CaseB E R x₀ W)
    (s₀ s₁ δ G L : ℝ) (h01 : s₀ < s₁) (h1 : s₁ < 0) (w : ∀ k, ℝ → (Z (φ k)).M → ℝ)
    (hfam : ∀ᶠ k in atTop, Thm1569RowTransportFamily (Z (φ k)) (w k) s₀ δ G)
    (ψ : ∀ k, (Z (φ k)).M → ℝ) (hψ : ∀ᶠ k in atTop, Thm1569RowTestFn (Z (φ k)) s₁ L (ψ k)) :
    Tendsto (fun k => thm1569RowTranslationTested (Z (φ k)) (w k) s₀ s₁ (ψ k)) atTop
      (𝓝 0) := by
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
  -- (K-W4ᵗ): the tested second error term tends to `0`
  have h2e := (hB Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB s₀ s₁ δ G L h01 h1 w hfam ψ hψ).abs
  rw [abs_zero] at h2e
  have hsum := h1e.add h2e
  rw [zero_add] at hsum
  -- (K-W2ᵗ) on each late row, and the squeeze on the absolute value
  have habs : Tendsto (fun k => |thm1569RowTranslationTested (Z (φ k)) (w k) s₀ s₁ (ψ k)|)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => abs_nonneg _) ?_ hsum
    filter_upwards [hfam, hfin, hψ] with k hk hkf hkψ
    exact hD Y (Z (φ k)) (w k) s₀ s₁ δ G L (ψ k) h01 h1 hk hkψ hkf.ne
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr habs

/-- **(K-W-TL) over the tested route**: (K-W1) + (K-W2ᵗ) + (K-W3) + (K-W4ᵗ) + (K-W5ᵗ).
Add-only sibling of J715's `thm1569TransportedTranslationLaw_of_children`; it does not use
the `L¹` display `eq_diff_i_integral_soliton` nor the signed Claim. -/
theorem thm1569TransportedTranslationLaw'_of_children
    (h1 : Thm1569RowTransplantStatement.{u} E)
    (h2 : Thm1569RowDuhamelTestedDefectStatement.{u} E)
    (h3 : Thm1569RowTensorL2Statement.{u} E)
    (h4 : Thm1569RowDuhamelTestedClaimStatement.{u} E)
    (h5 : Thm1569TranslationLawTestedPassageStatement.{u} E) :
    Thm1569TransportedTranslationLawStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
    a M ha hlt hS hI hIn hcompat Dg Wt hWt
  obtain ⟨δ, G, w, hfam, htied⟩ := h1 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀
    h₁ h₀ h01 h1x p₁ v hv hvc a M ha hlt hS hI hIn hcompat Dg Wt hWt
  have hs₁ : s₁ < 0 := by rw [hx₀] at h1x; exact h1x
  have hT : ∀ (L : ℝ) (ψ : ∀ k, (Z (φ k)).M → ℝ),
      (∀ᶠ k in atTop, Thm1569RowTestFn (Z (φ k)) s₁ L (ψ k)) →
      Tendsto (fun k => thm1569RowTranslationTested (Z (φ k)) (w k) s₀ s₁ (ψ k)) atTop
        (𝓝 0) := fun L ψ hψ =>
    thm1569RowTranslationTested_tendsto_zero_of_children h2 h3 h4 Y Z hlim φ R C hZ hWS
      x₀ hx₀ W hCB s₀ s₁ δ G L h01 hs₁ w hfam ψ hψ
  have hΛ := h5 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
    a M ha hlt hS hI hIn hcompat Dg Wt hWt δ G w hfam htied hT
  unfold thm1569LimitTranslationDefect at hΛ
  exact eq_neg_of_add_eq_zero_left hΛ

end RicciFlow.Bamler.Structure
