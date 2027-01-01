/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSmallScaleNullAeSubseqProof
import RicciFlow.Bamler.Structure.NashRowLiminfRadiusSmoothProof
import RicciFlow.Bamler.MetricFlow.SubseqRadiusSelection

/-! # Child 1 of the subsequence null child, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma `Lem_tdrrm` (a), (b) (l.4741–4747),
proof l.4770–4860, in the general setting of `NashSubseqRadiusStatement'`
(`NashSmallScaleNullAeSubseqProof.lean`): `Setting P C W H_n`, restriction-branch rows
`NashSupportRow'` with bounded pole times. Assertion (g) of `Lem_tdrrm` is not used.

`NashSubseqRadiusStatement' E` is closed over two children, the general-setting forms of the
children of `noncollapsedRFLimitTdrrm_of_children` (`NoncollapsedRFLimitTdrrm.lean`):

* `NashRowRadiusUniqueStatement' E` (`Cl_rrm_RRstar_conv` (b), l.4778–4791): at a point of `ℛ*`
  below the top, two converging row families have the same limit of radii;
* `NashRowRadiusExtensionStatement' E` (the extension claim, l.4815, l.4834–4860): a countable
  `Q` such that hereditary limits on `Q` give limits at every point below the top.

Proved here: the existence of converging row families (Bamler II, `SYNThmExistencConvSeq`, from
`ConvergesWithinOnCompacts.exists_pointConvergesWithin_of_full_times`), `Cl_rrm_RRstar_conv` (a)
along a subsequence (`nashRowLiminfRadiusSmooth'`), `Cl_rrm_conv_pt` in hereditary form
(`nashRow_pointSelection`), the diagonal (`exists_subseq_forall_of_diagonal`) on the points below
the top, and assertion (b).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **Child 1: `Cl_rrm_RRstar_conv` (b)** (l.4778–4791) in the general setting: at a point `z`
of `ℛ*` strictly below a later limit time, if the radii `r_Rm` of one row family converging to
`z` within `C` tend to `v`, so do those of any other.

*Why true.* By the smooth convergence at `z` (Lemma 9.23, `lemma923_chart_uniform_bounded`, and
Bamler II, Theorem 9.21 (a), (c)), two families converging to `z ∈ ℛ*` have row distance tending
to `0` at eventually equal times (`tendsto_edist_of_worldline`, with the row-chart worldlines of
the compact row flows); `r_Rm` is `1`-Lipschitz in space with `|∂_t r_Rm²| ≤ C(n)`
(`curvatureRadius_liminf_limsup_eq_of_tendsto`). Port of `noncollapsedRFLimitTdrrmUnique`
(`NoncollapsedRFLimitTdrrmUnique.lean`) to `NashSupportRow'` rows; est. 150–300 lines. -/
def NashRowRadiusUniqueStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ z : (P none).flow.SpaceTime, (∃ s ∈ (P none).times, (z.time : ℝ) < s) →
    z ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
    ∀ (X X' : ∀ k, (P (some k)).flow.SpaceTime) (v : ℝ≥0∞),
      C.PointConvergesWithin (fun o => (extend z X o).time) (fun o => (extend z X o).point) W →
      C.PointConvergesWithin (fun o => (extend z X' o).time) (fun o => (extend z X' o).point)
        W →
      Tendsto (fun k => (ρ k).radius (X k)) atTop (𝓝 v) →
      Tendsto (fun k => (ρ k).radius (X' k)) atTop (𝓝 v)

variable (E) in
/-- **Child 2: the extension claim of `Lem_tdrrm`** (l.4815, l.4834–4860) in the general
setting. There is a countable `Q` such that, along every strict subsequence `κ` for which every
`q ∈ Q` below the top has a hereditary limit of radii (along every further subsequence), every
point below the top has a limit of radii along `κ`.

*Why true.* Take `Q` countable and dense in `ℛ`
(`secondCountableTopology_regularPart_of_ordConnected`).
On `ℛ*(κ)` the radii are uniformly `1`-Lipschitz with `|∂_t r_Rm²| ≤ C(n)` and the maps `ψ_i` are
almost isometric, so the limits on `Q ∩ ℛ*(κ)` extend (radius modulus, l.4836–4846) and child 1
carries them to every family. Off `ℛ*(κ)` the limit is `0`: otherwise a further subsequence `η`
has radii `> e`, so `z ∈ ℛ*(κ ∘ η) ⊆ ℛ` (`nashRowLiminfRadiusSmooth'`); a nearby `q ∈ Q` has
hereditary value `> e / 2`, and Bamler II, Theorem 9.24 (`SYNConvParabNbhd`, with the
noncollapsing from the pole bound and the bounded pole times) gives a family converging to `z`
along `κ` with positive `liminf`, so `z ∈ ℛ*(κ)`. Port of
`noncollapsedRFLimitTdrrmExtension_of_children` and its two children (radius modulus,
neighbourhood) to `NashSupportRow'` rows; est. 300–500 lines, split first. -/
def NashRowRadiusExtensionStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) → (∀ o, (P o).times.Nontrivial) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∃ Q : Set (P none).flow.SpaceTime, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      (∀ q ∈ Q, (∃ s ∈ (P none).times, (q.time : ℝ) < s) →
        ∃ v : ℝ≥0∞, Hered (RadiusConvergesAlong C W fun n => (ρ n).radius) κ q v) →
      ∃ rad : (P none).flow.SpaceTime → ℝ≥0∞, ∀ z : (P none).flow.SpaceTime,
        (∃ s ∈ (P none).times, (z.time : ℝ) < s) →
        RadiusConvergesAlong C W (fun n => (ρ n).radius) κ z (rad z)

/-- **Existence of converging row families** (Bamler II, `SYNThmExistencConvSeq`): in the
setting, every limit point is the limit within `C` of some row points. -/
theorem nashRow_exists_conv {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    {H : ℝ≥0} (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial)
    (z : (P none).flow.SpaceTime) :
    ∃ X : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X o).time) (fun o => (extend z X o).point) W := by
  obtain ⟨x, rfl, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k)) (fun k => (hIn (some k)).nonempty)
    hS.hConcentrated z
  have hx : extend (x none) (fun k => x (some k)) = x := by
    funext o
    cases o <;> rfl
  exact ⟨fun k => x (some k), by rw [hx]; exact hconv⟩

/-- **`Cl_rrm_conv_pt` in hereditary form** (l.4794–4810), at a point below the top: along every
strict subsequence `κ` there are a further subsequence `μ` and a value `v` with hereditary
convergence of radii along `κ ∘ μ`. As in `tdrrm_pointSelection_of_children`, with the existence
of converging families (`nashRow_exists_conv`), `Cl_rrm_RRstar_conv` (a)
(`nashRowLiminfRadiusSmooth'`) and child 1, each along a subsequence. -/
theorem nashRow_pointSelection (hun : NashRowRadiusUniqueStatement'.{u} E)
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    {T : ℝ} (hT : ∀ k, (ρ k).top ≤ T) (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (z : (P none).flow.SpaceTime) (hz : ∃ s ∈ (P none).times, (z.time : ℝ) < s) :
    ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∃ v : ℝ≥0∞,
      Hered (RadiusConvergesAlong C W fun n => (ρ n).radius) (κ ∘ μ) z v := by
  obtain ⟨ys, hys⟩ := nashRow_exists_conv (hS.comp_strictMono hκ) (fun o => hIn (o.map κ)) z
  obtain ⟨v, μ, hμ, hv⟩ := CompactSpace.tendsto_subseq fun k => (ρ (κ k)).radius (ys k)
  refine ⟨μ, hμ, v, fun σ hσ ys' hys' => ?_⟩
  have hμσ : StrictMono (μ ∘ σ) := hμ.comp hσ
  have hκμσ : StrictMono (κ ∘ (μ ∘ σ)) := hκ.comp hμσ
  have hY := pointConvergesWithin_reindex_comp (σ := κ) hμσ hys
  have hYt : Tendsto (fun k => (ρ (κ (μ (σ k)))).radius (ys (μ (σ k)))) atTop (𝓝 v) :=
    hv.comp hσ.tendsto_atTop
  rcases eq_or_ne v 0 with h0 | hpos
  · subst h0
    by_contra hnt
    rw [ENNReal.tendsto_nhds_zero] at hnt
    push Not at hnt
    obtain ⟨ε, hε, hfr⟩ := hnt
    have hfr' : ∃ᶠ k in atTop, ε < (ρ (κ (μ (σ k)))).radius (ys' k) := hfr
    obtain ⟨η, hη, hηε⟩ := extraction_of_frequently_atTop hfr'
    have hκη : StrictMono (κ ∘ (μ ∘ σ) ∘ η) := hκμσ.comp hη
    have hY' := pointConvergesWithin_reindex_comp (σ := κ ∘ (μ ∘ σ)) hη hys'
    have hY'' := pointConvergesWithin_reindex_comp (σ := κ ∘ (μ ∘ σ)) hη hY
    have hlim : 0 < liminf (fun k => (ρ (κ (μ (σ (η k))))).radius (ys' (η k))) atTop :=
      hε.trans_le (le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall fun k => (hηε k).le))
    have hmem := nashRowLiminfRadiusSmooth' _ _ W (hS.comp_strictMono hκη)
      (fun o => hIn (o.map _)) τ₀ Y₀ hτ₀ _ ⟨T, fun k => hT _⟩ z hz _ hY' hlim
    have ht := hun _ _ W (hS.comp_strictMono hκη) (fun o => hIn (o.map _)) τ₀ Y₀ hτ₀ _
      ⟨T, fun k => hT _⟩ z hz hmem _ _ 0 hY'' hY' (hYt.comp hη.tendsto_atTop)
    have hev := (ENNReal.tendsto_nhds_zero.mp ht) (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨k, hk⟩ := hev.exists
    exact absurd ((hηε k).trans_le hk) (not_lt.mpr ENNReal.half_le_self)
  · have hlim : 0 < liminf (fun k => (ρ (κ (μ (σ k)))).radius (ys (μ (σ k)))) atTop := by
      rw [hYt.liminf_eq]
      exact pos_iff_ne_zero.mpr hpos
    have hmem := nashRowLiminfRadiusSmooth' _ _ W (hS.comp_strictMono hκμσ)
      (fun o => hIn (o.map _)) τ₀ Y₀ hτ₀ _ ⟨T, fun k => hT _⟩ z hz _ hY hlim
    exact hun _ _ W (hS.comp_strictMono hκμσ) (fun o => hIn (o.map _)) τ₀ Y₀ hτ₀ _
      ⟨T, fun k => hT _⟩ z hz hmem _ ys' v hY hys' hYt

/-- **`NashSubseqRadiusStatement'` over its two children** (`Lem_tdrrm` (a), (b)). The diagonal
selection `exists_subseq_forall_of_diagonal` on the points below the top, with the pointwise
selection `nashRow_pointSelection` and child 2, gives `ψ` and the radius `R` (set to `0` at the
top); the converging families exist by `nashRow_exists_conv`, and (b) is
`nashRowLiminfRadiusSmooth'` along `ψ`. -/
theorem nashSubseqRadius'_of_children (hun : NashRowRadiusUniqueStatement'.{u} E)
    (hext : NashRowRadiusExtensionStatement'.{u} E) : NashSubseqRadiusStatement'.{u} E := by
  classical
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop
  obtain ⟨T, hT⟩ := hTop
  obtain ⟨Q, hQ, hQext⟩ := hext P C W hS hIn τ₀ Y₀ hτ₀ ρ ⟨T, hT⟩
  obtain ⟨μ, hμ, rad, hrad⟩ := exists_subseq_forall_of_diagonal
    (X := {z : (P none).flow.SpaceTime // ∃ s ∈ (P none).times, (z.time : ℝ) < s})
    (fun κ x v => RadiusConvergesAlong C W (fun n => (ρ n).radius) κ x.1 v)
    (fun κ x v m h => radiusConvergesAlong_of_shift κ x.1 v m h)
    (fun κ hκ x => nashRow_pointSelection hun hS hIn hτ₀ ρ hT κ hκ x.1 x.2)
    ⟨Subtype.val ⁻¹' Q, hQ.preimage Subtype.val_injective, fun κ hκ hQv => by
      obtain ⟨r, hr⟩ := hQext κ hκ fun q hq hqB => hQv ⟨q, hqB⟩ hq
      exact ⟨fun x => r x.1, fun x => hr x.1 x.2⟩⟩ strictMono_id
  let R : (P none).flow.SpaceTime → ℝ≥0∞ := fun z =>
    if hz : ∃ s ∈ (P none).times, (z.time : ℝ) < s then rad ⟨z, hz⟩ else 0
  have hψ : StrictMono (id ∘ μ) := strictMono_id.comp hμ
  have hR : IsNashRowRadius (P := fun o => P (o.map (id ∘ μ))) (C.reindex (Option.map (id ∘ μ)))
      W (fun k => ρ ((id ∘ μ) k)) R := by
    intro z hz
    refine ⟨nashRow_exists_conv (hS.comp_strictMono hψ) (fun o => hIn (o.map _)) z,
      fun X hX => ?_⟩
    have hRz : R z = rad ⟨z, hz⟩ := dite_eq_left hz
    rw [hRz]
    exact hrad ⟨z, hz⟩ X hX
  refine ⟨id ∘ μ, hψ, R, hR, fun z hz hns => ?_⟩
  by_contra hne
  obtain ⟨X, hX⟩ := nashRow_exists_conv (hS.comp_strictMono hψ) (fun o => hIn (o.map _)) z
  have ht := (hR z hz).2 X hX
  have hlim : 0 < liminf (fun k => (ρ ((id ∘ μ) k)).radius (X k)) atTop := by
    rw [ht.liminf_eq]
    exact pos_iff_ne_zero.mpr hne
  exact hns (nashRowLiminfRadiusSmooth' _ _ W (hS.comp_strictMono hψ) (fun o => hIn (o.map _))
    τ₀ Y₀ hτ₀ _ ⟨T, fun k => hT _⟩ z hz X hX hlim)

end RicciFlow.Bamler.Structure
