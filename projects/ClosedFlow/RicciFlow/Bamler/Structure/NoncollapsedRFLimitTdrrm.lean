/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseqStarCoverUnif
import RicciFlow.Bamler.MetricFlow.SubseqRadiusSelection

/-! # `Lem_tdrrm` (a), (b) in the Subsection 2.3 setting, over source-step children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 15.16 (`Lem_tdrrm`, l.4741–4748),
proof l.4770–4860. `NoncollapsedRFLimitTdrrmStatement` is closed over four children, one per
source step, all in the Subsection 2.3 setting and along an arbitrary strict subsequence `κ`:

* `NoncollapsedRFLimitTdrrmExistsStatement` (Bamler II `SYNThmExistencConvSeq`, cited l.4799):
  every point of `𝒳_{<0}` is the limit, within `𝔉 ∘ κ`, of some row points;
* `NoncollapsedRFLimitTdrrmSmoothStatement` (`Cl_rrm_RRstar_conv` (a), l.4777–4787): a positive
  `liminf` of the radii along a converging family puts the limit in `ℛ*(κ)`;
* `NoncollapsedRFLimitTdrrmUniqueStatement` (`Cl_rrm_RRstar_conv` (b), l.4778–4791): at a point
  of `ℛ*(κ)`, two converging families have the same limit of radii;
* `NoncollapsedRFLimitTdrrmExtensionStatement` (the extension claim, l.4834–4860): there is a
  countable `Q` such that hereditary limits on `Q` along `κ` give limits everywhere along `κ`.

Proved here: `Cl_rrm_conv_pt` in hereditary form (`tdrrm_pointSelection_of_children`, l.4794–
4810, from the first three children and the sequential compactness of `[0, ∞]`), the diagonal
(`exists_subseq_radiusConvergesAlong`, `SubseqRadiusSelection.lean`), assertion (b) from (a)
(`tdrrm_zero_of_not_mem`, by the first two children), and the conversion to
`IsSubseqCurvatureRadius`.

Box #6, `bamStruct_thm_2_5*`, `Cor_RRstar_RR`, `Box210NullEveryStatement` and `ℛ = ℛ*` are not
used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **`ℛ*(κ)`**: the smooth-convergence set of the subsequence `κ`, with the regularity data of
`NoncollapsedRFLimitTdrrmStatement`. -/
abbrev tdrrmSmoothSet
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial) (κ : ℕ → ℕ) :
    Set L.flow.SpaceTime :=
  smoothSet (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
    (L.C.reindex (Option.map κ)) ∅
    (fun o => hS.ordConnected_times (o.map κ)) (fun o => hIn (o.map κ))
    (fun o => hS.regularPartsCompatible' (o.map κ))

/-- **Row points `ys` converge to `x` along `κ`**, within `𝔉 ∘ κ` (journal Definition 6.10, the
empty time-wise set). -/
abbrev TdrrmConverges (κ : ℕ → ℕ) (x : L.flow.SpaceTime)
    (ys : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime) : Prop :=
  (L.C.reindex (Option.map κ)).PointConvergesWithin
    (fun o => (extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ)) x ys o).time)
    (fun o => (extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ)) x ys o).point)
    ∅

end NoncollapsedRFLimit

/-! ## The children -/

/-- **Child: existence of converging row points** (Bamler II, `SYNThmExistencConvSeq`, used at
l.4799 of Bamler III). Along every strict subsequence `κ`, every `x ∈ 𝒳_{<0}` is the limit within
`𝔉 ∘ κ` of some row points.

*Why true.* Bamler II's existence theorem for 𝔽-convergence within a correspondence on compact
time-intervals (all times of `(-T_∞, 0)` are limit times, the limit is fully defined): it gives a
full sequence `x_i → x`, and its restriction to `κ` converges along `κ`
(`pointConvergesWithin_reindex_comp`). -/
def NoncollapsedRFLimitTdrrmExistsStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (_hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (_hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (κ : ℕ → ℕ), StrictMono κ → ∀ x : L.flow.SpaceTime,
    ∃ ys : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime,
      L.TdrrmConverges κ x ys

/-- **Child: `Cl_rrm_RRstar_conv` (a)** (l.4777–4787), along a strict subsequence `κ`: if row
points converge to `x` along `κ` and `liminf_k r_Rm(ys_k) > 0`, then `x ∈ ℛ*(κ)`.

*Why true.* By `Lem_conv_P_star` the points lie in some `P*(x_i, 0; A, -T)`; with the
noncollapsing (2.13), `Prop_NN_variation_bound` and Bamler I's `HKThmNLC` give
`liminf |B(ys_k, r')| > 0` for some `0 < r' < liminf r_Rm(ys_k)`. The rows are compact smooth Ricci
flows, so `P(ys_k; r')` is unscathed with `|Rm| ≤ r'^{-2}`; the limit times `(-T_∞, 0)` have no
maximum, so the terminal clauses are void, and `ys` is a witness of Definition 9.20 at `x`. -/
def NoncollapsedRFLimitTdrrmSmoothStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (κ : ℕ → ℕ), StrictMono κ → ∀ (x : L.flow.SpaceTime)
    (ys : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime),
    L.TdrrmConverges κ x ys → 0 < liminf (fun k => L.rowRadius (κ k) (ys k)) atTop →
    x ∈ L.tdrrmSmoothSet hS hIn κ

/-- **Child: `Cl_rrm_RRstar_conv` (b)** (l.4778–4791), along a strict subsequence `κ`: at
`x ∈ ℛ*(κ)`, if the radii of one converging family tend to `v`, so do those of any other.

*Why true.* By the smooth convergence at `x` (Bamler II, the diffeomorphisms `ψ_i` of
Subsection 2.3 / Theorem 9.31), any two families converging to `x ∈ ℛ*` eventually lie in
`P(ys_k; r')` of each other for every `r' > 0`; `r_Rm` is `1`-Lipschitz in space and
`|∂_t r_Rm²| ≤ C(n)`, so the radii have the same `liminf` and `limsup`. -/
def NoncollapsedRFLimitTdrrmUniqueStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (κ : ℕ → ℕ), StrictMono κ → ∀ x ∈ L.tdrrmSmoothSet hS hIn κ,
    ∀ (ys ys' : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime)
      (val : ℝ≥0∞), L.TdrrmConverges κ x ys → L.TdrrmConverges κ x ys' →
    Tendsto (fun k => L.rowRadius (κ k) (ys k)) atTop (𝓝 val) →
    Tendsto (fun k => L.rowRadius (κ k) (ys' k)) atTop (𝓝 val)

/-- **Child: the extension claim of `Lem_tdrrm`** (l.4834–4860). There is a countable
`Q ⊆ 𝒳_{<0}` such that, along every strict subsequence `κ` for which every `q ∈ Q` has a
hereditary limit of radii (along every further subsequence), every point has a limit of radii
along `κ`.

*Why true.* Take `Q` countable and dense in `ℛ` (l.4815). On `ℛ*(κ)` the radii are uniformly
`1`-Lipschitz with `|∂_t r_Rm²| ≤ C(n)` (l.4838) and `r_Rm ∘ ψ_i` converges on `Q ∩ ℛ*(κ)`, so it
converges locally uniformly on `ℛ*(κ)`, which with `Cl_rrm_RRstar_conv` (b) gives the limit at
points of `ℛ*(κ)`. At `x ∉ ℛ*(κ)`, the limit is `0`: otherwise along a further subsequence
`x ∈ ℛ*` with a positive limit, the hereditary values at nearby points of `Q` would be close to
it, and `SYNConvParabNbhd` (assertion (g)) would put `x ∈ ℛ*(κ)` already (l.4848–4859). -/
def NoncollapsedRFLimitTdrrmExtensionStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (_hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (_hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial),
    ∃ Q : Set L.flow.SpaceTime, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      (∀ q ∈ Q, ∃ val : ℝ≥0∞, Hered (RadiusConvergesAlong L.C ∅ L.rowRadius) κ q val) →
      ∃ rad : L.flow.SpaceTime → ℝ≥0∞, ∀ x, RadiusConvergesAlong L.C ∅ L.rowRadius κ x (rad x)

/-! ## The assembly -/

/-- **`Cl_rrm_conv_pt` in hereditary form** (l.4794–4810). Along every strict subsequence `κ`,
every point has a further subsequence `ρ` and a value `v` with hereditary convergence of radii
along `κ ∘ ρ`. Take converging points `ys` (existence child) and `ρ` with
`r_Rm(ys_{ρ k}) → v` (`[0, ∞]` is sequentially compact). Along `κ ∘ ρ ∘ σ`, compare a converging
family `ys'` with `ys ∘ ρ ∘ σ`: if `v > 0`, the limit is in `ℛ*` (smooth child) and the unique
child applies; if `v = 0` and `r_Rm(ys') ↛ 0`, a further subsequence `η` has `r_Rm(ys' ∘ η) > ε`,
so the limit is in `ℛ*(κ ρ σ η)` and the unique child forces `r_Rm(ys' ∘ η) → 0`. -/
theorem tdrrm_pointSelection_of_children
    (hex : NoncollapsedRFLimitTdrrmExistsStatement)
    (hsm : NoncollapsedRFLimitTdrrmSmoothStatement)
    (hun : NoncollapsedRFLimitTdrrmUniqueStatement)
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (x : L.flow.SpaceTime) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ val : ℝ≥0∞,
      Hered (RadiusConvergesAlong L.C ∅ L.rowRadius) (κ ∘ ρ) x val := by
  obtain ⟨ys, hys⟩ := hex L hS hIn κ hκ x
  obtain ⟨val, ρ, hρ, hv⟩ := CompactSpace.tendsto_subseq (fun k => L.rowRadius (κ k) (ys k))
  refine ⟨ρ, hρ, val, fun σ hσ ys' hys' => ?_⟩
  have hρσ : StrictMono (ρ ∘ σ) := hρ.comp hσ
  have hY : L.TdrrmConverges (κ ∘ (ρ ∘ σ)) x (fun k => ys ((ρ ∘ σ) k)) :=
    pointConvergesWithin_reindex_comp (σ := κ) hρσ hys
  have hYt : Tendsto (fun k => L.rowRadius (κ (ρ (σ k))) (ys (ρ (σ k)))) atTop (𝓝 val) :=
    hv.comp hσ.tendsto_atTop
  have hκρσ : StrictMono (κ ∘ (ρ ∘ σ)) := hκ.comp hρσ
  rcases eq_or_ne val 0 with h0 | hpos
  · subst h0
    by_contra hnt
    rw [ENNReal.tendsto_nhds_zero] at hnt
    push Not at hnt
    obtain ⟨ε, hε, hfr⟩ := hnt
    have hfr' : ∃ᶠ k in atTop, ε < L.rowRadius (κ (ρ (σ k))) (ys' k) :=
      hfr
    obtain ⟨η, hη, hηε⟩ := extraction_of_frequently_atTop hfr'
    have hY' : L.TdrrmConverges (κ ∘ (ρ ∘ σ) ∘ η) x (fun k => ys' (η k)) :=
      pointConvergesWithin_reindex_comp (σ := κ ∘ (ρ ∘ σ)) hη hys'
    have hY'' : L.TdrrmConverges (κ ∘ (ρ ∘ σ) ∘ η) x (fun k => ys ((ρ ∘ σ) (η k))) :=
      pointConvergesWithin_reindex_comp (σ := κ ∘ (ρ ∘ σ)) hη hY
    have hlim : 0 < liminf (fun k => L.rowRadius (κ (ρ (σ (η k)))) (ys' (η k))) atTop :=
      hε.trans_le (le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall fun k => (hηε k).le))
    have hmem := hsm L hS hIn (κ ∘ (ρ ∘ σ) ∘ η) (hκρσ.comp hη) x _ hY' hlim
    have ht := hun L hS hIn (κ ∘ (ρ ∘ σ) ∘ η) (hκρσ.comp hη) x hmem _ _ 0 hY'' hY'
      (hYt.comp hη.tendsto_atTop)
    have hev := (ENNReal.tendsto_nhds_zero.mp ht) (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨k, hk⟩ := hev.exists
    exact absurd ((hηε k).trans_le hk) (not_lt.mpr ENNReal.half_le_self)
  · have hlim : 0 < liminf (fun k => L.rowRadius (κ (ρ (σ k))) (ys (ρ (σ k)))) atTop := by
      rw [hYt.liminf_eq]
      exact pos_iff_ne_zero.mpr hpos
    have hmem := hsm L hS hIn (κ ∘ (ρ ∘ σ)) hκρσ x _ hY hlim
    exact hun L hS hIn (κ ∘ (ρ ∘ σ)) hκρσ x hmem _ ys' val hY hys' hYt

/-- **Assertion (b) from assertion (a)** (`Lem_tdrrm` (b), via `Cl_rrm_RRstar_conv` (a)): if the
radii converge along `κ` to `rad x` at every point, then `rad = 0` off `ℛ*(κ)`. -/
theorem tdrrm_zero_of_not_mem
    (hex : NoncollapsedRFLimitTdrrmExistsStatement)
    (hsm : NoncollapsedRFLimitTdrrmSmoothStatement)
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {rad : L.flow.SpaceTime → ℝ≥0∞}
    (hrad : ∀ x, RadiusConvergesAlong L.C ∅ L.rowRadius κ x (rad x))
    (z : L.flow.SpaceTime) (hz : z ∉ L.tdrrmSmoothSet hS hIn κ) : rad z = 0 := by
  by_contra hne
  obtain ⟨ys, hys⟩ := hex L hS hIn κ hκ z
  have ht := hrad z ys hys
  have hlim : 0 < liminf (fun k => L.rowRadius (κ k) (ys k)) atTop := by
    rw [ht.liminf_eq]
    exact pos_iff_ne_zero.mpr hne
  exact hz (hsm L hS hIn κ hκ z ys hys hlim)

/-- **`RadiusConvergesAlong` at every point is `IsSubseqCurvatureRadius`**: a family over
`ℕ ∪ {∞}` is `extend` of its limit point and its row points. -/
theorem isSubseqCurvatureRadius_of_forall
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    {κ : ℕ → ℕ} {rad : L.flow.SpaceTime → ℝ≥0∞}
    (hrad : ∀ x, RadiusConvergesAlong L.C ∅ L.rowRadius κ x (rad x)) :
    IsSubseqCurvatureRadius L κ rad := by
  intro X hX
  have hXe : X = extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ))
      (X none) (fun k => X (some k)) := by
    funext o
    cases o <;> rfl
  rw [hXe] at hX
  exact hrad (X none) (fun k => X (some k)) hX

/-- **`NoncollapsedRFLimitTdrrmStatement` over the four source-step children.** The diagonal
selection `exists_subseq_radiusConvergesAlong` (from `κ₀ = id`), with the pointwise selection
`tdrrm_pointSelection_of_children` and the extension child, gives `κ` and `r̃` with (a); (b) is
`tdrrm_zero_of_not_mem`. -/
theorem noncollapsedRFLimitTdrrm_of_children
    (hex : NoncollapsedRFLimitTdrrmExistsStatement)
    (hsm : NoncollapsedRFLimitTdrrmSmoothStatement)
    (hun : NoncollapsedRFLimitTdrrmUniqueStatement)
    (hext : NoncollapsedRFLimitTdrrmExtensionStatement) :
    NoncollapsedRFLimitTdrrmStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn
  obtain ⟨κ, hκ, rad, hrad⟩ := exists_subseq_radiusConvergesAlong
    (P := pairFamily L.toSmoothSeq Tinf L.limit) (C := L.C) (J := ∅) (r := L.rowRadius)
    (tdrrm_pointSelection_of_children hex hsm hun L hS hIn) (hext L hS hIn) strictMono_id
  exact ⟨κ, hκ, rad, isSubseqCurvatureRadius_of_forall L hrad,
    tdrrm_zero_of_not_mem hex hsm L hS hIn hκ hrad⟩

end RicciFlow.Bamler.Structure
