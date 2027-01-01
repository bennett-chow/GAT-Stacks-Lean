/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusSubseqToFullProof
import RicciFlow.Bamler.Structure.Thm1560RowSliceChartNbhdProof
import RicciFlow.Bamler.Structure.Thm1560NashBallKidsProof
import RicciFlow.Bamler.Structure.Thm1560LimitRadiusProof

/-! # The family transfer child, split at the pole time

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31 (b), (c));
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_tdrrm` (a), l.4743.

`thm1560SlabRadiusFamilyTransfer_of_compare` proves the frozen
`Thm1560SlabRadiusFamilyTransferStatement` (`Thm1560SlabRadiusSubseqToFullProof.lean`) over two
open children, which compare the radii `r̃` selected (`Lem_tdrrm` (a)) along two subsequences
`φ ∘ κ` and `φ ∘ σ` of the same limit `(φ, R, C)` at one regular point `z`:

* **Child (i)** `Thm1560SlabRadiusCompareAwayStatement` (**open**): if `r̃_κ(z) ≥ r` and the
  cylinder `P(z; r/2)` stays below the pole time, `t(z) + r²/4 < 0`, then `r̃_σ(z) > r/2`.
* **Child (ii)** `Thm1560SlabRadiusCompareNearStatement` (**open**): the same when
  `-r²/4 ≤ t(z) < 0`, so that `P(z; r/2)` reaches the pole time `0`.

## Proof of the assembly

Suppose the slab radii of the whole-sequence family `a k → z` are not eventually `> r/2`. Then
they are `≤ r/2` along a strictly increasing `σ` (`Filter.extraction_of_frequently_atTop`).
Select `r̃_κ` along a subsequence of `φ ∘ κ` and `r̃_σ` along a subsequence of `φ ∘ σ`
(`thm1560_exists_slabWindowRadius`, with `isLimitRowSlabLimit_subseq`).

* The family `x` along `κ` converges to `z` within the subsequence correspondence of `κ`, and its
  radii are eventually `≥ r > θ` for every `θ < r`; by `thm1560_ofReal_le_slabRadius_of_eventually`
  (`Lem_tdrrm` (a)), `r̃_κ(z) ≥ θ` for every `θ < r`, hence `r̃_κ(z) ≥ r`.
* The children give `r̃_σ(z) > r/2`, so by `thm1560WindowRadiusFrequent` the radii of
  `a ∘ σ` are frequently `> r/2`, a contradiction.

## Refute notes

*On the definition.* `selbrSlabRadius` is `curvatureRadius` of the row solution on its slab
`[shiftStart, 0]`, and `curvatureRadius` intersects the time window `[t - ρ², t + ρ²]` with that
slab (`IsCurvatureRadius`, `D.carrier`). So the radius is truncated at the row's pole time `0`,
but **not** below it: the stretch `[-δ, 0]` of the rows is inside the window, while the limit
carries smooth convergence only on `ℛ ⊆ {t < 0}`. Child (ii) is therefore not trivial.

*Child (i).* Not refuted. Along `φ ∘ κ` the rows have `|Rm| ≤ (1 + o(1)) r⁻²` on `P(x_m; r)`;
by Theorem 9.31 the limit has `|Rm| ≤ r⁻²` on `P(z; r) ∩ {t < 0}`, which lies in `ℛ`
(`Lem_tdrrm` (g)). As `t(z) + r²/4 < 0`, the closed cylinder `P(z; r/2 + ε)` lies in
`{t ≤ -δ}` for small `ε, δ > 0`, a compact part of `ℛ`; the convergence is smooth there along
`φ ∘ σ` too (`limitRowRegularStar`), so the rows along `σ` have `|Rm| ≤ (1 + o(1)) r⁻²` on
`P(a_k; r/2 + ε/2)`, and `r̃_σ(z) ≥ r/2 + ε/2`.

*Child (ii).* Not refuted, but the stretch `[-δ, 0]` needs pseudolocality: a curvature bubble
formed there in the rows along `σ` would be invisible in the limit. At time `-δ` the rows are
`C^∞`-close near `a_k` to a region of the limit with `|Rm| ≤ r⁻²`, noncollapsed by the entropy
bound, hence almost Euclidean at a fixed small scale `ε r`; Perelman's pseudolocality (cf.
`RicciFlow.Pseudolocality`, `closed_pseudolocality`) bounds `|Rm|` by `C(εr)⁻²` on `[-δ, 0]`,
and Shi's local estimates bound `∂_t Rm`, so `|Rm| ≤ (1 + o(1)) r⁻²` persists over `[-δ, 0]`
as `δ → 0`. The missing formal steps are the passage from smooth convergence on `ℛ` to the
initial almost-Euclidean geometry of the rows, and Shi's local derivative estimates.

No `Thm214Nash`, `hBoot`, `Box210` nullity, all-`φ`/all-`Δ` hypothesis, `ℛ = ℛ*`, survival,
`SurvivalFloorExit`, endpoint floor or static-limit times clause is a binder here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (i): the selected radius at a regular point does not depend on the subsequence,
away from the pole** (Bamler II Theorem 9.31 (b), (c); Bamler III `Lem_tdrrm` (a), (g)). For an
`𝔽`-limit `(φ, R, C)` of limit rows with tolerances tending to `0`, radii `r̃_κ`, `r̃_σ` selected
along subsequences of `φ ∘ κ` and `φ ∘ σ` (`Thm1560IsSlabWindowRadius`), a regular point `z`
and `r > 0` with `t(z) + r²/4 < 0`: `r̃_κ(z) ≥ r` implies `r̃_σ(z) > r/2`.

*Why true.* `r̃_κ(z) ≥ r` gives `|Rm| ≤ r⁻²` on `P(z; r) ∩ {t < 0} ⊆ ℛ` in the limit (Theorem
9.31 along `φ ∘ κ`). The closed cylinder `P(z; r/2 + ε)` lies in `{t ≤ -δ}`, a compact part of
`ℛ`, on which the convergence is smooth along `φ ∘ σ` as well; so the rows along `σ` have
`|Rm| ≤ (1 + o(1)) r⁻²` on `P(a_k; r/2 + ε/2)` for families `a_k → z`, whence
`r̃_σ(z) ≥ r/2 + ε/2`. No pole time is involved. -/
def Thm1560SlabRadiusCompareAwayStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (ψ₁ : ℕ → ℕ) (Rad₁ : R.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) ψ₁ Rad₁ →
      ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (ψ₂ : ℕ → ℕ) (Rad₂ : R.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius Z (φ ∘ σ) R (thm1528SubseqCorrespondence Z φ R C σ) ψ₂ Rad₂ →
      ∀ (z : R.flow.SpaceTime), z ∈ R.flow.regularPart →
      ∀ r : ℝ, 0 < r → (z.time : ℝ) + r ^ 2 / 4 < 0 →
        ENNReal.ofReal r ≤ Rad₁ z → ENNReal.ofReal (r / 2) < Rad₂ z

variable (E) in
/-- **Child (ii): the same comparison when `P(z; r/2)` reaches the pole time** (Bamler II
Theorem 9.31; Perelman's pseudolocality; Shi's local estimates). Hypotheses as in
`Thm1560SlabRadiusCompareAwayStatement`, but with `-r²/4 ≤ t(z) < 0`.

*Why true.* Below the time `-δ` the argument of child (i) applies. On `[-δ, 0]` the limit gives
no smooth convergence, and the slab radius of the rows does see that stretch (the window of
`curvatureRadius` is truncated at the row time `0`, not before). At time `-δ` the rows along `σ`
are `C^∞`-close near `a_k` to a region of the limit with `|Rm| ≤ r⁻²`, noncollapsed by the
entropy bound, so almost Euclidean at a fixed scale `ε r`; pseudolocality bounds `|Rm|` there by
`C (ε r)⁻²` on `[-δ, 0]`, and Shi's local estimates bound `|∂_t Rm|` by `C(r)`, so
`|Rm| ≤ r⁻² + o(1) + C(r) δ` on `P(a_k; r/2 + ε') ∩ {t ≥ -δ}`; letting `δ → 0` slowly gives
`r̃_σ(z) > r/2`. A curvature bubble formed on `[-δ_k, 0]`, `δ_k → 0`, in the rows along `σ` is
what this excludes; without pseudolocality it would be invisible in the limit. -/
def Thm1560SlabRadiusCompareNearStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (ψ₁ : ℕ → ℕ) (Rad₁ : R.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) ψ₁ Rad₁ →
      ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (ψ₂ : ℕ → ℕ) (Rad₂ : R.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius Z (φ ∘ σ) R (thm1528SubseqCorrespondence Z φ R C σ) ψ₂ Rad₂ →
      ∀ (z : R.flow.SpaceTime), z ∈ R.flow.regularPart → (z.time : ℝ) < 0 →
      ∀ r : ℝ, 0 < r → -(r ^ 2 / 4) ≤ (z.time : ℝ) →
        ENNReal.ofReal r ≤ Rad₁ z → ENNReal.ofReal (r / 2) < Rad₂ z

/-- A family along `κ` converging within `C` (reindexed along `κ`) converges within the
subsequence correspondence `thm1528SubseqCorrespondence Z φ R C κ`. -/
theorem limitRowPointConverges_of_pointsConvergeWithin [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (κ : ℕ → ℕ) (z : R.flow.SpaceTime)
    (xs : ∀ n, (Z (φ (κ n))).slabPair.flow.SpaceTime)
    (h : (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) z xs o).time)
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) z xs o).point) ∅) :
    LimitRowPointConverges (thm1528SubseqCorrespondence Z φ R C κ) z xs := by
  refine pointConvergesWithin_heq_transport (thm1528_subseq_domains_eq Z φ κ)
    (thm1528_subseq_family_heq Z φ κ R) (thm1528SubseqCorrespondence_heq Z φ R C κ)
    (X₂ := MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z φ R (o.map κ)) z xs) ?_ h
  refine Function.hfunext rfl fun o o' ho => ?_
  obtain rfl := eq_of_heq ho
  cases o <;> rfl

/-- **`Thm1560SlabRadiusFamilyTransferStatement` over the two comparison children.** -/
theorem thm1560SlabRadiusFamilyTransfer_of_compare
    (haway : Thm1560SlabRadiusCompareAwayStatement.{u} E)
    (hnear : Thm1560SlabRadiusCompareNearStatement.{u} E) :
    Thm1560SlabRadiusFamilyTransferStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ s x z hz hzt hconv r hr hev a ha
  -- the radius selected along `φ ∘ κ` is at least `r` at `z`
  obtain ⟨ψ₁, Rad₁, hRad₁⟩ :=
    thm1560_exists_slabWindowRadius hlim (isLimitRowSlabLimit_subseq hZ hκ)
  obtain ⟨xs, hxs, hxconv⟩ := hconv
  have hxs' := limitRowPointConverges_of_pointsConvergeWithin C κ z xs hxconv
  have hR₁ : ENNReal.ofReal r ≤ Rad₁ z := by
    refine le_of_forall_lt fun c hc => ?_
    have hcne : c ≠ ⊤ := ne_top_of_lt hc
    have hcr : c.toReal < r := by
      have := (ENNReal.toReal_lt_toReal hcne ENNReal.ofReal_ne_top).2 hc
      rwa [ENNReal.toReal_ofReal hr.le] at this
    set θ : ℝ := (c.toReal + r) / 2 with hθ
    have hθr : θ < r := by linarith
    have hcθ : c < ENNReal.ofReal θ := by
      rw [← ENNReal.ofReal_toReal hcne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := c)])).2
        (by linarith)
    refine hcθ.trans_le (thm1560_ofReal_le_slabRadius_of_eventually hlim
      (isLimitRowSlabLimit_subseq hZ hκ) hRad₁ hzt hxs' ?_)
    filter_upwards [hev] with m hm
    have h1 := (hxs m).1
    have h2 := (hxs m).2
    change ENNReal.ofReal θ < selbrSlabRadius Z R (φ (κ m)) (xs m).point.val (xs m).time
    rw [h1, h2]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hθr).trans_le hm
  -- contradiction along a subsequence where the radii of `a` stay `≤ r/2`
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨σ, hσ, hσP⟩ := Filter.extraction_of_frequently_atTop hne
  obtain ⟨ψ₂, Rad₂, hRad₂⟩ :=
    thm1560_exists_slabWindowRadius hlim (isLimitRowSlabLimit_subseq hZ hσ)
  have hR₂ : ENNReal.ofReal (r / 2) < Rad₂ z := by
    rcases lt_or_ge ((z.time : ℝ) + r ^ 2 / 4) 0 with hlt | hle
    · exact haway Y Z hlim φ R C hZ κ hκ ψ₁ Rad₁ hRad₁ σ hσ ψ₂ Rad₂ hRad₂ z hz r hr hlt hR₁
    · exact hnear Y Z hlim φ R C hZ κ hκ ψ₁ Rad₁ hRad₁ σ hσ ψ₂ Rad₂ hRad₂ z hz hzt r hr
        (by linarith) hR₁
  have hfreq := thm1560WindowRadiusFrequent Y Z hlim (φ ∘ σ) R
    (thm1528SubseqCorrespondence Z φ R C σ) (isLimitRowSlabLimit_subseq hZ hσ) ψ₂ Rad₂ hRad₂ z
    hzt (r / 2) hR₂ (fun k => a (σ k)) (limitRowPointConverges_subseq ha hσ)
  obtain ⟨k, hk⟩ := hfreq.exists
  exact hσP k hk

end RicciFlow.Bamler.Structure
