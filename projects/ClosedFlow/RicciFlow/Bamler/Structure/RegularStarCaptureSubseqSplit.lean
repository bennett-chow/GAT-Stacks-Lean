/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarCaptureProof
import RicciFlow.Bamler.Structure.NashRowLimitCurvatureRadiusFloorProof
import RicciFlow.Bamler.Structure.LimitChartPathNeighbourhoodProof
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses

/-! # The subsequence-form capture over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4794–4806), citing
Bamler II, Theorem 9.31. `RegularStarCaptureSubseqStatement` (`RegularStarCaptureProof.lean`) is
closed over three children:

* (S) `RegularStarUnscathedSubseqStatement`: `P(X'_k; s'')` unscathed along a further subsequence;
* (L) `RegularStarChartCoverSubseqStatement`: along `σ ∘ ns`, a finite family of atlas-form charts
  with compact pieces `Q_j × [α_j, β_j]` on which `|Rm_{g^∞}| ≤ s'⁻²`, whose stage images
  eventually cover `P(X'_k; s'')`;
* (Rm) `ConvergenceChartCurvatureMarginStatement`: the `C²` margin of one atlas-form chart, i.e.
  `|Rm_{g^∞}| ≤ c` on a compact piece gives `|Rm_{g^k}| ∘ ψ_k ≤ c'` there for large `k`, `c < c'`.

Main results:
* `regularStarCaptureSubseq_of_children` : the capture ⇐ (S) + (L) + (Rm);
* `nashRowLimitCurvatureRadiusFloor'_of_captureChildren` : B1-iii ⇐ (S) + (L) + (Rm), with iii-a
  from `nashRowLimitCurvatureSubseqStar'_of_transferCore nashTransferCore'`.

Not used: `NashRowStarCoverStatement'`, `NashTransferCoreStatement'` consumers other than via
`nashTransferCore'`, B / B1 / B1-ii, `Lem_tdrrm` (g).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal Manifold

universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(S) Unscathed capture along a further subsequence of every subsequence**, with the
hypotheses of `RegularStarCaptureSubseqStatement`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4794–4806; Bamler II Theorem 9.31.

*Why true.* Along `σ ∘ ns` the atlas of `thm921_atlas_of_setting` covers the compact
`K = cl P(z; s₁)` (`s'' < s₁ < s'`) by finitely many members. Paths of `g^k_{t_k}`-length `< s''`
from `X'_k` lift (Theorem 9.21(c) and Claim 9.21.1) to `g^∞`-paths of length `< s₁` from points
`x'_k → z`, so the slice ball `B(X'_k, s'')` lies in the stage image of `K` (compact closure), and
its points survive along stage chart worldlines over `[t_k - s''², t_k + s''²]`, which lies in
`(t(z) - s'², t(z) + s'²)` for large `k`.

*Size.* 200–300 lines (path lifting over a finite sub-atlas). -/
def RegularStarUnscathedSubseqStatement : Prop :=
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
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᶠ k in atTop,
        RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' (some (σ (τ k)))
          (X' (σ (τ k))) s''

/-- **(L) A finite chart cover of `P(X'_k; s'')` along a further subsequence**, with the hypotheses
of `RegularStarCaptureSubseqStatement`: for every subsequence `σ` there are `ns` and finitely many
atlas-form charts `K_j` along `σ ∘ ns`, compact sets `Q_j` of their limit chart manifolds and
limit chart time intervals `[α_j, β_j]` such that `|Rm_{g^∞}| ≤ s'⁻²` in the limit charts on
`Q_j × [α_j, β_j]`, and for large `k` every point of `P(X'_k; s'')` (in `ℛ^{σ(ns k)}`) is a stage
chart point `(K_j.chart k)(ψ^j_k(p), s)` with `p ∈ Q_j`, `s ∈ [α_j, β_j]` a relatively interior
stage chart time.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4794–4806; Bamler II Theorem 9.31 ((a), (c)) in the
atlas form `thm921_atlas_of_setting`.

*Why true.* Fix `s'' < s₁ < s₂ < s'`. The compact `cl P(z; s₁)` lies in the interior of
`P(z; s₂) ⊆ ℛ*` below the top; cover it by finitely many compact chart boxes `Q_j × [α_j, β_j]`
of atlas members along `σ ∘ ns` (relatively interior times), inside `P(z; s₂)`, where
`|Rm_{g^∞}| ≤ s'⁻²` (`RegularCurvatureBound` at `z`, curvature naturality). Path lifting as in (S)
puts `B(X'_k, s'')` in the stage image of `cl P(z; s₁)`, and the worldlines over
`[t_k - s''², t_k + s''²]` stay in the stage images of the boxes (stage charts have constant
worldlines; Claim 9.21.1 at chart changes).

*Size.* 200–300 lines (shares the path lifting of (S)). -/
def RegularStarChartCoverSubseqStatement : Prop :=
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
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (m : ℕ)
      (K : Fin m → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
        (C.reindex (Option.map (σ ∘ ns))) W)
      (Q : ∀ j, Set (K j).lim.Carrier) (α β : Fin m → ℝ),
      (∀ j, IsCompact (Q j)) ∧ (∀ j, Icc (α j) (β j) ⊆ (K j).lim.times) ∧
      (∀ j, ∀ s ∈ Icc (α j) (β j), ∀ p ∈ Q j,
        curvDerivNorm 0 ((K j).lim.metric s) p ≤ (s' ^ 2)⁻¹) ∧
      ∀ᶠ k in atTop, ∀ w ∈ regularParabolicBall hS.ordConnected_times hIn
          hS.regularPartsCompatible' (some (σ (ns k))) (X' (σ (ns k))) s'',
        ∃ j, ∃ p ∈ Q j, ∃ s ∈ Icc (α j) (β j), ∃ hs : s ∈ ((K j).chart k).openTimes,
          ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨s, hs.1⟩) = w

/-- **(Rm) The `C²` curvature margin of one atlas-form chart**: if `|Rm_{g^∞}| ≤ c` on
`Q × [α, β]` in the limit chart (`Q` compact, `[α, β]` limit chart times) and `c < c'`, then for
large `n`, `|Rm_{g^n}|(ψ_n(p)) ≤ c'` in the stage chart at every `(p, s) ∈ Q × [α, β]`.

*Source.* Bamler II Theorem 9.21(a) (smooth convergence `ψ_n^* g^n → g^∞`), used in Bamler III
l.4804–4806 for `|Rm| ≤ s''⁻²` from `|Rm| ≤ s'⁻²`, `s'' < s'`.

*Why true.* `MetricTendsto` (order `2`) makes the pulled-back metrics `C²`-close to `g^∞_s`
uniformly on `Q × [α, β]`; `|Rm|` is natural under the local isometry `ψ_n`
(`curvDerivNorm_localPullMetric`) and, at a point with `|Rm_g| ≤ c`, `|Rm_h|_h ≤ |Rm_g|_g + ε`
once `h` is `C²`-close enough to `g` in `g`-normalized coordinates
(`metricRm04_difference_norm_le_of_metricDerivNorm_le` and the norm comparison), uniformly
since `|Rm_g| ≤ c` on the piece. If `c < 0` the piece is empty.

*Size.* 100–150 lines. -/
def ConvergenceChartCurvatureMarginStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {J : Set ℝ}
    (K : ConvergenceChart P C J) (Q : Set K.lim.Carrier), IsCompact Q →
    ∀ α β : ℝ, Icc α β ⊆ K.lim.times → ∀ c c' : ℝ, c < c' →
    (∀ s ∈ Icc α β, ∀ p ∈ Q, curvDerivNorm 0 (K.lim.metric s) p ≤ c) →
    ∀ᶠ n in atTop, ∀ s ∈ Icc α β, ∀ p ∈ Q,
      curvDerivNorm 0 ((K.chart n).metric s) (K.toCarrier n p) ≤ c'

/-- **The subsequence-form capture over (S), (L) and (Rm).** (S) gives `τ₁`; (L) along `σ ∘ τ₁`
gives `ns` and the chart cover; (Rm) on each of the finitely many pieces, with
`s'⁻² < s''⁻²`, gives the stage curvature bound; curvature naturality
(`rmBoundedOn_of_regularChart`) reads it in every chart of `ℛ^k`. -/
theorem regularStarCaptureSubseq_of_children
    (hU : RegularStarUnscathedSubseqStatement.{u})
    (hL : RegularStarChartCoverSubseqStatement.{u})
    (hRm : ConvergenceChartCurvatureMarginStatement.{u}) :
    RegularStarCaptureSubseqStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s' σ hσ
  obtain ⟨τ₁, hτ₁, hU₁⟩ :=
    hU P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s' σ hσ
  obtain ⟨ns, hns, m, K, Q, α, β, hQ, hαβ, hlim, hcov⟩ :=
    hL P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s'
      (σ ∘ τ₁) (hσ.comp hτ₁)
  have hlt : (s' ^ 2)⁻¹ < (s'' ^ 2)⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_left₀ hs''s' hs''.le two_ne_zero)
  have hmar : ∀ᶠ k in atTop, ∀ j, ∀ s ∈ Icc (α j) (β j), ∀ p ∈ Q j,
      curvDerivNorm 0 (((K j).chart k).metric s) ((K j).toCarrier k p) ≤ (s'' ^ 2)⁻¹ :=
    eventually_all.2 fun j =>
      hRm (K j) (Q j) (hQ j) (α j) (β j) (hαβ j) _ _ hlt (hlim j)
  refine ⟨τ₁ ∘ ns, hτ₁.comp hns, ?_⟩
  filter_upwards [hns.tendsto_atTop.eventually hU₁, hcov, hmar] with k hUk hck hmk
  refine ⟨hUk, hUk.1, ?_⟩
  intro ψ hψ p hp
  have hp' : (ψ p).1 ∈ regularParabolicBall hS.ordConnected_times hIn
      hS.regularPartsCompatible' (some (σ (τ₁ (ns k)))) (X' (σ (τ₁ (ns k)))) s'' := by
    rw [regularParabolicBall, dite_eq_left hUk.1]
    exact ⟨ψ p, hp, rfl⟩
  obtain ⟨j, q, hq, s, hs, hso, heq⟩ := hck _ hp'
  exact rmBoundedOn_of_regularChart (o := some (σ (τ₁ (ns k)))) hS.ordConnected_times hIn
    hS.regularPartsCompatible' ((K j).chart k) {ψ p}
    (fun y hy => ⟨((K j).toCarrier k q, ⟨s, hso.1⟩), hso, by rw [hy]; exact heq,
      hmk j s hs q hq⟩) ψ hψ p rfl

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (S), (L) and (Rm)**: iii-a is `nashRowLimitCurvatureSubseqStar'_of_transferCore`
over the unconditional `nashTransferCore'` (J292), and the capture is
`regularStarCaptureSubseq_of_children`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_captureChildren
    (hU : RegularStarUnscathedSubseqStatement.{u})
    (hL : RegularStarChartCoverSubseqStatement.{u})
    (hRm : ConvergenceChartCurvatureMarginStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_subseqStar_captureSubseq
    (nashRowLimitCurvatureSubseqStar'_of_transferCore (nashTransferCore' (E := E)))
    (regularStarCaptureSubseq_of_children hU hL hRm)

end RicciFlow.Bamler.Structure
