/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569TransportedTranslationLawSplit

/-! # Theorem 15.69, (15.71): truth check of the Duhamel Claim (K-W4), split of (K-W5) (J725)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof of (15.71),
display `eq_diff_i_integral_soliton` (l.5642–5646), the Claim (l.5650–5705) and the limit
passage (l.5707–5709). Children of J715's split `thm1569TransportedTranslationLaw_of_children`
(`Thm1569TransportedTranslationLawSplit`).

## Verdict on (K-W4) `Thm1569RowDuhamelClaimStatement`: OVER-STRONG relative to the source

Not refuted, and not proved by the source. Reasons.

1. *The source proves only the signed form.* The Claim (l.5650–5653) is
   `|∫_h^{t₁} ∫ ∇□(τfᵢ) · ∇u'' dνᵢ_t dt| → 0`; its proof (l.5657–5704) integrates by parts
   against `dν_t` itself (`∫ ∇F · ∇u dν = ∫ F (∇f · ∇u - Δu) dν`, `F = □(τf) + n/2 + W`) and only
   ever bounds that signed space-time integral. This is `Thm1569RowDuhamelClaimSignedStatement`
   below (true by the source's proof).
2. *The source display is not a valid inequality as written.* By Duhamel,
   `D(·, t₁) = ∫ P_{t,t₁}(2τ S · ∇²u'') dt - ∫ P_{t,t₁}(∇F · ∇u'') dt`; the `L¹(ν_{t₁})` norm of
   the second piece is `∫ |∫ P_{t,t₁}(∇F · ∇u'') dt| dν_{t₁}` (J715's `thm1569RowDuhamelB`, the
   quantity of (K-W4)), which dominates the signed integral (reproduction) and equals it only when
   the Duhamel term has one sign. With `S = 0` the display would read `∫ |D| dν ≤ |∫ D dν|`. So the
   signed Claim does not bound `∫ |D| dν_{t₁}`, and (K-W2) + signed Claim does NOT feed (K-W5),
   which consumes `L¹` vanishing. The static case (`Thm_limit_from_static`, l.5486–5494) has
   no such term and is fine.
3. *Neither suggested correction gives a sound glue.* "Absolute value inside"
   (`∫∫ |∇F · ∇u''| dν dt → 0`) is STRONGER than (K-W4) and needs `L¹(ν)` control of `∇w`
   (third derivatives of `f`); no source bound. The signed form is true but insufficient (2).
   No primed glue is written: a glue over the paper's display would rest on an unjustified leaf.
4. *Truth assessment of (K-W4) itself.* Given (K-W2), (K-W3) (true) and the triangle
   inequality, (K-W4) is equivalent to `‖Dₖ(·, s₁)‖_{L¹(ν)} → 0` for every eventually transported
   family with `|∇wₖ| ≤ G`. Duality (`σ = sgn`, adjoint flow `σ_t`, `|σ_t| ≤ 1`) and the
   source's integration by parts reduce the Duhamel term to the source's two terms (with `σ_t` in
   place of `1`; the source's bounds go through) plus the NEW term `∫∫ F ∇σ_t · ∇u'' dν dt`.
   Cauchy–Schwarz with `∫ |∇_y log K(x; ·)|² K dg ≤ n / (2(t₁ - t))` bounds it by
   `G √(n/2) ∫ ‖F_t‖_{L²(ν_t)} (t₁ - t)^{-1/2} dt`, which tends to `0` if `‖F‖_{L²(ν dt)} → 0`
   with time integrability `L^q_t`, `q > 2`. The source has only `∫∫ |F| dν → 0` (scalar
   almost-soliton identity) and `∫∫ F² dν ≤ C` (`Prop_improved_L2`). In the
   Eguchi–Hanson bubble model at scale `r → 0` (`|∇²f| ~ |∇f| / r` on the bubble) one gets
   `∫_bubble F² dν ~ r² → 0`, so no counterexample there; the missing input is an `L^p`, `p > 2`,
   (or uniform `L²`-integrability) bound for `W - wₖ` near the singular set, which may need
   `CSR(finrank E, 3)` (available from `Thm1569Statement`'s antecedent at hK assembly).
   *Gaussian check:* exact Gaussian rows, `f = |x|²/(4τ)`: `wₖ ≡ W = 0`, `F ≡ 0`, `D ≡ 0`; both
   forms are `0`.

Recommendation: keep (K-W4) frozen as the honest `L¹` statement; its proof needs the duality
route of 4 (a new analytic leaf: `L²`-smallness of `W - wₖ` with time integrability, plus the
adjoint-flow gradient bound), not the source's Claim.

## (K-W5): split into two named true steps

* (K-W5a) `Thm1569LimitTranslationDefectContinuousStatement`: `Λ` is continuous at `p₁`;
* (K-W5b) `Thm1569RowTranslationL1MassStatement`: if the read row defects are eventually
  `≥ ε` in absolute value on an open set around `p₁`, the `L¹(ν_{T+s₁})` norms are eventually
  `≥ c > 0` (measure lower bound of the images plus integrability);
* `thm1569TranslationLawLimitPassage_of_children : (K-W5a) → (K-W5b) → (K-W5)`.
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

/-! ## The signed Claim (what the source proves) -/

section Row

variable {Y : ℝ}

/-- **The signed second error term** of `eq_diff_i_integral_soliton` (TeX l.5646, l.5652):
`∫_{s₀}^{s₁} ∫ ∇□(τf) · ∇u''_{s₀}(·, t) dν_{T+t} dt` on one row. -/
def thm1569RowDuhamelSigned (X : LimitRow.{u} E Y) (w : ℝ → X.M → ℝ) (s₀ s₁ : ℝ) : ℝ :=
  ∫ t in Ioo s₀ s₁, ∫ x, (X.S.base.metric (X.T + t)).inner x
      (gradientFun (X.S.base.metric (X.T + t)) (thm1569RowBoxPot X t) x)
      (gradientFun (X.S.base.metric (X.T + t)) (thm1569RowFlow X w s₀ t) x)
    ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t)

end Row

variable (E) in
/-- **(K-W4ˢ): the Claim exactly as the source states and proves it** (TeX l.5650–5705), with
the binders of (K-W4): the absolute value of the signed space-time integral of
`∇□(τfₖ) · ∇u''ₖ` against `dν_t dt` tends to `0`.

*Why true (source route).* `□(τf) + n/2 + W = W - wₖ`; integration by parts against `dν_t`
(l.5660); `|∇u''| ≤ G` (`□|∇u''|² ≤ 0`); `∫∫ |W - wₖ| |∇f|² ≤ C` (Cauchy–Schwarz,
`eq_nab_f_4_bound_special`) and `∫∫ |W - wₖ| → 0` with the `b`-splitting for the `∇f` term;
`□*((wₖ - |W|)vₖ) ≤ 0` for `∫∫ |W - wₖ| |∇²u''|² ≤ C` and the `b`-splitting for the `Δu''` term.
NOT sufficient for (K-W5): see the module docstring, point 2. Not used by any glue here. -/
def Thm1569RowDuhamelClaimSignedStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        ∀ (s₀ s₁ δ G : ℝ), s₀ < s₁ → s₁ < 0 → ∀ w : ∀ k, ℝ → (Z (φ k)).M → ℝ,
          (∀ᶠ k in atTop, Thm1569RowTransportFamily (Z (φ k)) (w k) s₀ δ G) →
          Tendsto (fun k => |thm1569RowDuhamelSigned (Z (φ k)) (w k) s₀ s₁|) atTop (𝓝 0)

/-! ## (K-W5): the two steps -/

variable (E) in
/-- **(K-W5a): `Λ` is continuous at `p₁`** (TeX l.5707). Binders of (K-W5) up to the
transport `Wt`.

*Why true.* `U = thm1569ReproducedValue … v` and `u''^∞_h = thm1569TransportedValue … Wt h` are
chart reads of the regular-part heat kernel against compactly supported smooth data
(`contMDiffOn_regularPartHeatKernel_chartProd`; `Wt` jointly smooth with supports in one compact
set near `s₀`, `Thm1569IsTransport`), so they are `C¹` jointly in `(σ, q)`, resp. `(h, q)`, near
`(s₁, p₁)`, resp. `(s₀, p₁)`; the potential of `x₀` is smooth on `ℛ` (`K(x₀; ·) > 0` there), so
its gradient is continuous. Each term of `thm1569LimitTranslationDefect` is continuous in `q`
near `p₁` (`s₁ ∈ interior c₁.times`). *Model check:* Gaussian soliton: `Λ ≡ 0`. Est. 80-150. -/
def Thm1569LimitTranslationDefectContinuousStatement : Prop :=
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
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
            ContinuousAt (thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁
              s₀ (interior_subset h₁) (interior_subset h₀) v Wt) p₁

variable (E) in
/-- **(K-W5b): an `L¹` lower bound from a pointwise lower bound near `p₁`** (TeX l.5708).
Binders of (K-W5) up to the row family. If on some open `O' ∋ p₁` the read row defects
`|Dₖ(Dg.map k (c₁(q, s₁)))|` are eventually `≥ ε > 0`, then the `L¹(dν_{T+s₁})` norms
`thm1569RowTranslationL1` are eventually `≥ c` for some `c > 0`.

*Why true.* Shrink `O'` to a compact neighbourhood `O''` of `p₁` with `c₁(O'', s₁) ⊂ ℛ*` (window
times). For large `k`, `Dg.map k (c₁(O'', s₁))` lies in `Dg.domain k` (`exhausts`), is the image
of an injective smooth map (`injOn`), and has `ν_{T+s₁}`-measure `≥ c' > 0` (volume convergence
from `slice_metric`, kernel lower bound from `point_tendsto` and kernel convergence,
`K(x₀; ·) > 0` on `ℛ`). The row defect is continuous on the compact row (the family is jointly
smooth, `Thm1569RowTransportFamily`), so `|Dₖ|` is `ν`-integrable and the `L¹` norm is at least
`ε c'`. *Model check:* Gaussian rows, any `D` with `|D| ≥ ε` on a ball: `L¹ ≥ ε ν(ball)`.
Est. 120-200. -/
def Thm1569RowTranslationL1MassStatement : Prop :=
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
          (_h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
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
              ∀ (O' : Set c₁.Carrier), IsOpen O' → p₁ ∈ O' → ∀ ε : ℝ, 0 < ε →
              (∀ᶠ k in atTop, ∀ q ∈ O', ε ≤ |thm1569RowTranslationDefect (Z (φ k)) (w k) s₀ s₁
                  (Dg.map k (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩)))|) →
              ∃ c : ℝ, 0 < c ∧
                ∀ᶠ k in atTop, c ≤ thm1569RowTranslationL1 (Z (φ k)) (w k) s₀ s₁

/-- **(K-W5) over (K-W5a) and (K-W5b).** If `Λ(p₁) ≠ 0`, continuity gives `|Λ| ≥ 3|Λ(p₁)|/4`
on an open `O₁ ∋ p₁`; uniform convergence on `O` gives `|Dₖ| ≥ |Λ(p₁)|/2` on `O ∩ O₁` for large
`k`; (K-W5b) bounds the `L¹` norms below, contradicting their convergence to `0`. -/
theorem thm1569TranslationLawLimitPassage_of_children
    (ha : Thm1569LimitTranslationDefectContinuousStatement.{u} E)
    (hb : Thm1569RowTranslationL1MassStatement.{u} E) :
    Thm1569TranslationLawLimitPassageStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
    a M ha' hlt hS hI hIn hcompat Dg Wt hWt δ G w hfam hU hL1
  obtain ⟨O, hO, hpO, hconv⟩ := hU
  set Λ := thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
    (interior_subset h₁) (interior_subset h₀) v Wt with hΛdef
  by_contra hne
  have hpos : 0 < |Λ p₁| := abs_pos.mpr hne
  set ε := |Λ p₁| / 4 with hεdef
  have hε : 0 < ε := by positivity
  have hcont : ContinuousAt Λ p₁ := ha Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀
    h₁ h₀ h01 h1x p₁ v hv hvc Wt hWt
  have hnb : {q | dist (Λ q) (Λ p₁) < ε} ∈ 𝓝 p₁ :=
    hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  obtain ⟨O₁, hO₁sub, hO₁, hpO₁⟩ := mem_nhds_iff.mp hnb
  have hlow : ∀ᶠ k in atTop, ∀ q ∈ O ∩ O₁, 2 * ε ≤
      |thm1569RowTranslationDefect (Z (φ k)) (w k) s₀ s₁
        (Dg.map k (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩)))| := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with k hk q hq
    have h1 := hk q hq.1
    have h2 : dist (Λ q) (Λ p₁) < ε := hO₁sub hq.2
    rw [Real.dist_eq] at h1 h2
    have h3 := abs_sub_abs_le_abs_sub (Λ p₁) (Λ q)
    have h4 := abs_sub_abs_le_abs_sub (Λ q)
      (thm1569RowTranslationDefect (Z (φ k)) (w k) s₀ s₁
        (Dg.map k (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))))
    rw [abs_sub_comm] at h2
    linarith
  obtain ⟨c, hc, hck⟩ := hb Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01
    h1x p₁ v hv hvc a M ha' hlt hS hI hIn hcompat Dg Wt hWt δ G w hfam (O ∩ O₁)
    (hO.inter hO₁) ⟨hpO, hpO₁⟩ (2 * ε) (by positivity) hlow
  obtain ⟨k, hk1, hk2⟩ := (hck.and (hL1.eventually (gt_mem_nhds hc))).exists
  linarith

end RicciFlow.Bamler.Structure
