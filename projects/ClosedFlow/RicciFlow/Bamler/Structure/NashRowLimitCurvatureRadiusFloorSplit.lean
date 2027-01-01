/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowOriginalRadiusSmallScaleUpperProof
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence

/-! # Child B1-iii (limit curvature bound ⇒ row curvature floor), over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_RRstar_conv` (b) (l.4770–4790)
and `Cl_rrm_conv_pt` (a) (l.4794–4806). Target: `NashRowLimitCurvatureRadiusFloorStatement'`
(child B1-iii of `NashRowOriginalRadiusSmallScaleUpperProof.lean`).

* `NashRowLimitCurvatureSubseqStarStatement'` (**iii-a**, `ℛ ⊆ ℛ*(φψ)` near `z`): along every
  subsequence `φ` there is a further `ψ` such that the regular parabolic ball `P(z; s')` of the
  limit lies in `ℛ*` of the subsequence `φ ∘ ψ` (under Assumption 15.6 at `Δ = 3`).
* `NashRowStarRadiusCaptureStatement'` (**iii-b**, capture and curvature transfer, no
  subsequence and no Assumption 15.6): if `P(z; s')` is unscathed in `ℛ`, carries
  `|Rm| ≤ s'⁻²` and lies in `ℛ*`, then `r_Rm(X'_k) ≥ s''` eventually, for every `s'' < s'`
  and every row sequence `X' → z`.
* `nashRowLimitCurvatureRadiusFloor'_of_children` (proved): B1-iii from iii-a and iii-b. Along
  `φ ∘ ψ` the standing assumptions hold (`Setting.comp_strictMono`), iii-b applies to the
  reindexed family, and the sub-subsequence principle returns to the original sequence.

## Non-circularity

Neither child mentions `NashRowStarCoverStatement'`, `lem1527RegularStar_of_starCover` or the
closers of boxes 2.16′/2.18.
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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **Child iii-a: `P(z; s') ⊆ ℛ*` along a further subsequence of every subsequence**
(`Cl_rrm_RRstar_conv` (b), l.4780–4790, the step `ℛ ⊆ ℛ*` near `z`), under Assumption 15.6 at
`Δ = 3`. In the setting of B1-iii (`θ` with its two-sided window inside the limit times,
`0 < s' < θ`, `P(z; s')` unscathed in `ℛ` with `|Rm| ≤ s'⁻²`), for every strictly increasing
`φ` there is a strictly increasing `ψ` such that every point of the regular parabolic ball
`P(z; s')` of the limit is a point of smooth convergence of the subsequence `φ ∘ ψ`.

*Why true.* Every point `y` of `P(z; s')` is in `ℛ` and its time lies in
`[t(z) - s'², t(z) + s'²]`, strictly inside the limit times (`s' < θ`). Choose `ψ` with
`φ ∘ ψ` admitting `r̃` (`Lem_tdrrm`, one subsequence for all points). B2 along `φ ∘ ψ`
(`nashRowStratumCover'`, `nashRowOffStratumRadius'`, applied to the reindexed setting) and
Theorem 15.28(b) give the null condition for `𝒮*(φ ∘ ψ)`; `Thm_NN_in_limit` (c) gives
`𝒩_y(r²) ≥ -ε₀` at `y ∈ ℛ`, then (b) gives `r̃_{φψ}(y) > 0`, and `Cl_rrm_RRstar_conv` (a)
along `φ ∘ ψ` (`nashRowLiminfRadiusSmooth'` for the reindexed setting) puts `y` in
`ℛ*(φ ∘ ψ)`. This is the argument of `NoncollapsedRFLimitSubseqSmoothSubsetStatement`
(W = ∅ there) in the general setting with `NashSupportRow'` rows. Estimated size: 150–250
lines of glue over the proved B2 pieces and Theorem 15.28(b)/`Thm_NN_in_limit` along
subsequences. -/
def NashRowLimitCurvatureSubseqStarStatement' : Prop :=
  CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3 →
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
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' ⊆
        smoothSet (P := fun o => P (o.map (φ ∘ ψ))) (C.reindex (Option.map (φ ∘ ψ))) W
          (fun o => hS.ordConnected_times (o.map (φ ∘ ψ))) (fun o => hIn (o.map (φ ∘ ψ)))
          (fun o => hS.regularPartsCompatible' (o.map (φ ∘ ψ)))

variable (E) in
/-- **Child iii-b: smooth convergence on `P(z; s')` captures the row parabolic balls**
(`Cl_rrm_conv_pt` (a), l.4794–4806, capture and curvature transfer). In the setting of
B1-iii WITHOUT Assumption 15.6, if `θ` has its two-sided window inside the limit times,
`0 < s' < θ`, `P(z; s')` is unscathed in `ℛ`, carries `|Rm| ≤ s'⁻²`, and every point of it lies
in `ℛ*`, then for every row sequence `X' → z` within `C` (time-wise on `W`) and every
`0 < s'' < s'`, eventually `r_Rm(X'_k) ≥ s''`.

*Why true.* Fix `s'' < s₁ < s'`. The closure of `P(z; s₁)` is a compact subset of the open
`P(z; s') ⊆ ℛ*`; Definition 9.20 at its points and compactness (finitely many witness charts,
Bamler II Theorem 9.31 on `ℛ*`) give diffeomorphisms onto their images in the rows, almost
isometric for large `k`, defined on `P(z; s₁)`. Since `X'_k → z` within `C`, the images contain
`P(X'_k; s'')` for large `k` (the time window `[t_k - s''², t_k + s''²]` lies inside the row
times by the window hypotheses and `t_k → t(z)`), so `P(X'_k; s'')` is unscathed, and the
curvature bound passes from `|Rm| ≤ s'⁻² < s''⁻²` in the limit to the rows. Hence
`r_Rm(X'_k) ≥ s''`. Compare `rowRadiusFloorSmooth'` (the converse direction, through the same
row charts `NashSupportRow'.exists_rowRegularChart`). Estimated size: 200–350 lines; split along
the compact chart cover and the capture. -/
def NashRowStarRadiusCaptureStatement' : Prop :=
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
      ∀ᶠ k in atTop, ENNReal.ofReal s'' ≤ (ρ k).radius (X' k)

/-- The sub-subsequence principle for eventual statements. -/
private theorem eventually_of_forall_strictMono_exists' {p : ℕ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ i in atTop, p (φ (ψ i))) :
    ∀ᶠ k in atTop, p k := by
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨φ, hφ, hp⟩ := Filter.extraction_of_frequently_atTop hne
  obtain ⟨ψ, -, hev⟩ := h φ hφ
  obtain ⟨i, hi⟩ := hev.exists
  exact hp (ψ i) hi

/-- **Child B1-iii over iii-a and iii-b.** For `c < s'` pick a real `c < s'' < s'`. For every
subsequence `φ`, iii-a gives `ψ` with `P(z; s') ⊆ ℛ*(φ ∘ ψ)`; the standing assumptions, the
rows, the window and the limit bounds pass to `φ ∘ ψ` (the limit index is unchanged), and
iii-b gives `r_Rm(X'_{φ(ψ i)}) ≥ s''` eventually. The sub-subsequence principle gives it along
the original sequence, so `liminf r_Rm(X'_k) ≥ s'' > c`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_children
    (hstar : NashRowLimitCurvatureSubseqStarStatement'.{u} E)
    (hcap : NashRowStarRadiusCaptureStatement'.{u} E) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E := by
  intro hcsr I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z θ hθ ha hb s' hs' hs'θ hun hcurv X' hX'
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨s'', -, hcs'', hs''⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  have hs''0 : 0 < s'' := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hcs'')
  have hs''s' : s'' < s' := (ENNReal.ofReal_lt_ofReal_iff'.1 hs'').1
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal s'' ≤ (ρ k).radius (X' k) := by
    refine eventually_of_forall_strictMono_exists' fun φ hφ => ?_
    obtain ⟨ψ, hψ, hsub⟩ :=
      hstar hcsr P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z θ hθ ha hb s' hs' hs'θ hun hcurv φ hφ
    have hσ : StrictMono (φ ∘ ψ) := hφ.comp hψ
    obtain ⟨T, hT⟩ := hTop
    have hconv : (C.reindex (Option.map (φ ∘ ψ))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (φ ∘ ψ))) z (fun i => X' ((φ ∘ ψ) i)) o).time)
        (fun o => (extend (P := fun o => P (o.map (φ ∘ ψ))) z (fun i => X' ((φ ∘ ψ) i)) o).point)
        W :=
      (pointConvergesWithin_congr (extend_comp (φ ∘ ψ) z X') W).mp (hX'.comp_strictMono hσ)
    exact ⟨ψ, hψ, hcap (fun o => P (o.map (φ ∘ ψ))) (C.reindex (Option.map (φ ∘ ψ))) W
      (hS.comp_strictMono hσ) (fun o => hIn (o.map (φ ∘ ψ))) τ₀ Y₀ hτ₀
      (fun i => ρ ((φ ∘ ψ) i)) ⟨T, fun i => hT _⟩ z θ hθ ha hb s' hs' hs'θ hun hcurv hsub
      (fun i => X' ((φ ∘ ψ) i)) hconv s'' hs''0 hs''s'⟩
  exact lt_of_lt_of_le hcs'' (le_liminf_of_le (by isBoundedDefault) hev)

end RicciFlow.Bamler.Structure
