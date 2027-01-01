/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowRadiusCaptureProof
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # b1-U and b1-Rm over one subsequence-form capture child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4794–4806), citing
Bamler II, Theorem 9.31. Children of `nashRowStarRegularCapture'_of_children`
(`NashRowRadiusCaptureProof.lean`).

The maps `ψ_k` of Theorem 9.31 exist in the library only along a further subsequence `σ ∘ ns` of
every subsequence `σ` (`thm921_atlas_of_setting`: a countable locally finite atlas of
`ConvergenceChart`s along `σ ∘ ns` covering `ℛ*` below the top). So both captures are reduced to
one child in that form, `RegularStarCaptureSubseqStatement`, through the subsequence principle
`eventually_of_forall_subseq`:

* `regularStarUnscathedCapture_of_subseq` : b1-U ⇐ the child;
* `regularStarCurvatureCapture_of_subseq` : b1-Rm ⇐ the child;
* `nashRowLimitCurvatureRadiusFloor'_of_subseqStar_captureSubseq` : B1-iii ⇐ iii-a + the child.

Not used: `NashRowStarCoverStatement'`, `NashTransferCoreStatement'` and its consumers,
B / B1 / B1-ii, `Lem_tdrrm` (g).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

/-- **b1 capture along a further subsequence of every subsequence**, in a general setting
`Setting P C W H` (no Nash rows), with the hypotheses of b1-U / b1-Rm: for every subsequence `σ`
there is a further subsequence `τ` such that, for large `k`, `P(X'_{σ(τ k)}; s'')` is unscathed in
`ℛ^{σ(τ k)}` and `|Rm| ≤ s''⁻²` on it.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4794–4806; Bamler II Theorem 9.31 (smooth
convergence on `ℛ*`, (c): `x_k → x_∞ ∈ ℛ*` within `C` iff `x_k = ψ_k(x'_k)` with `x'_k → x_∞`).

*Why true.* Fix `s'' < s₁ < s'`. `K = cl P(z; s₁)` is compact inside the open `P(z; s') ⊆ ℛ*`,
below the top (`t(z) + θ² < b`). Along `σ ∘ ns` (`thm921_atlas_of_setting`) finitely many atlas
members cover `K`; their stage maps `ψ_k` are time-preserving, `ψ_k^* g^k → g^∞` smoothly near
`K`, and the stage charts are regular charts (constant worldlines). By (c) `X'_k = ψ_k(x'_k)` with
`x'_k → z`. A `g^k_{t_k}`-path from `X'_k` of length `< s''` pulls back to a `g^∞`-path of length
`< s₁` from `x'_k`, so it cannot leave `ψ_k(K)`: `B(X'_k, s'')` lies in `ψ_k(K)`, relatively
compact; worldlines over `[t_k - s''², t_k + s''²] ⊆ (t(z) - s'², t(z) + s'²)` stay in the chart
images (unscathed). `|Rm_{g^k}| ∘ ψ_k → |Rm_{g^∞}| ≤ s'⁻² < s''⁻²` uniformly on `K` (the strict
margin).

*Size.* 250–400 lines; split next into (L) the slice-ball containment by path lifting over a
finite sub-atlas, (S) survival in the product chart boxes, (Rm) the `C²` margin. -/
def RegularStarCaptureSubseqStatement : Prop :=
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
            (X' (σ (τ k))) s'' ∧
          RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible'
            (some (σ (τ k))) (X' (σ (τ k))) s''

/-- **b1-U over the subsequence-form capture** (`eventually_of_forall_subseq`). -/
theorem regularStarUnscathedCapture_of_subseq
    (h : RegularStarCaptureSubseqStatement.{u}) :
    RegularStarUnscathedCaptureStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s'
  refine Bamler.MetricFlow.SmoothConvergence.eventually_of_forall_subseq
    (p := fun k => RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
      (X' k) s'') fun σ hσ => ?_
  obtain ⟨τ, hτ, hev⟩ :=
    h P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s' σ hσ
  exact ⟨τ, hτ, hev.mono fun _ hk => hk.1⟩

/-- **b1-Rm over the subsequence-form capture** (`eventually_of_forall_subseq`). -/
theorem regularStarCurvatureCapture_of_subseq
    (h : RegularStarCaptureSubseqStatement.{u}) :
    RegularStarCurvatureCaptureStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s'
  refine Bamler.MetricFlow.SmoothConvergence.eventually_of_forall_subseq
    (p := fun k => RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible'
      (some k) (X' k) s'') fun σ hσ => ?_
  obtain ⟨τ, hτ, hev⟩ :=
    h P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s' σ hσ
  exact ⟨τ, hτ, hev.mono fun _ hk => hk.2⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over iii-a and the subsequence-form capture**, through
`nashRowLimitCurvatureRadiusFloor'_of_subseqStar_regularCapture`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_subseqStar_captureSubseq
    (hstar : NashRowLimitCurvatureSubseqStarStatement'.{u} E)
    (h : RegularStarCaptureSubseqStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_subseqStar_regularCapture hstar
    (regularStarUnscathedCapture_of_subseq h) (regularStarCurvatureCapture_of_subseq h)

end RicciFlow.Bamler.Structure
