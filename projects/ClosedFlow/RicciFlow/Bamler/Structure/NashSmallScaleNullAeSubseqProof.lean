/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashTransferCoreSubseq

/-! # The subsequence null child over the curvature scale in the limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma `Lem_tdrrm` (a), (b) (l.4741–4747)
and Theorem `Thm_SS_dimension_bound_limit` (b) (l.4996, proof l.5017) in the general setting of
`NashSmallScaleNullAeSubseqStatement'` (Bamler II, Section 9.4, with `NashSupportRow'` rows of
bounded pole times).

The existing Theorem 15.28 tree is stated for limit-row windows (`Thm1528NullSliceAEStatement`,
`IsThm1528Radius`) or for whole rows with one common top time, `W = ∅` and `E = ℝⁿ`
(`exists_canonical_original_radius_ae_nullity`). This file isolates the two mathematical steps
of the subsequence null child in the general setting, with the curvature scale `r̃_Rm` as the
interface between them:

* `IsNashRowRadius C W ρ R`: `R` is the curvature scale in the limit along `C`
  (`Lem_tdrrm` (a)): at every limit point `z` strictly below some limit time, some row sequence
  converges to `z` within `C` (time-wise on `W`), and along every such sequence the curvature
  scales `r_Rm` of the rows converge to `R z`.
* `NashSubseqRadiusStatement' E` (**child 1**, `Lem_tdrrm` (a), (b)): after passing to a
  subsequence `ψ` there is such an `R` for the reindexed setting, and `R = 0` on
  `𝒮*(ψ)` below the top.
* `NashRowRadiusNullAeStatement' E` (**child 2**, Theorem 15.28(b) at almost every time, through
  the pole covers at `Δ = 1`): for every curvature scale `R` of a setting with such rows and
  every `z`, `ν_{z;s}({R = 0}) = 0` for almost every `s < 𝔱(z)`. This is the general-setting
  form of `Thm1528NullSliceAEStatement` (for any `Δ ≥ 1`, here at `Δ = 1`,
  `canonicalSplittingRegularity_one`), stated through the kernel at one point.
* `nashSmallScaleNullAeSubseq'_of_children`: `NashSmallScaleNullAeSubseqStatement' E` over the
  two children (`𝒮*_s(ψ) ⊆ {R = 0}_s` at `s < 𝔱(z)`, and monotonicity of the kernel measure).
* `nashTransferCore'_of_radiusChildren`: `NashTransferCoreStatement' E` over the same two.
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

/-- **The curvature scale in the limit along a correspondence** (Bamler III `Lem_tdrrm` (a),
l.4744): at every limit point `z` strictly below some limit time (the analogue of `𝒳_{<0}`),
some row sequence converges to `z` within `C` (time-wise on `W`; Bamler II, Definition 6.10),
and along every such sequence the curvature scales `r_Rm` of the rows converge to `R z`. -/
def IsNashRowRadius {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) {τ₀ Y₀ : ℝ}
    (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (R : (P none).flow.SpaceTime → ℝ≥0∞) : Prop :=
  ∀ z : (P none).flow.SpaceTime, (∃ s ∈ (P none).times, (z.time : ℝ) < s) →
    (∃ X : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X o).time) (fun o => (extend z X o).point) W) ∧
    ∀ X : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X o).time) (fun o => (extend z X o).point) W →
      Tendsto (fun k => (ρ k).radius (X k)) atTop (𝓝 (R z))

variable (E) in
/-- **Child 1: the curvature scale in the limit along a subsequence** (Bamler III `Lem_tdrrm`
(a), (b), l.4741–4747). In the setting of `NashSmallScaleNullAeSubseqStatement'`, there are a
subsequence `ψ` and a curvature scale `R` of the setting reindexed along `ψ`
(`IsNashRowRadius`) with `R = 0` on `𝒮*(ψ)` below the top, i.e. `R z > 0` makes the convergence
along `ψ` smooth at `z` (Definition 9.20; the volume clause from the pole bound and the bounded
pole times through Bamler I, Theorem 8.1 and Corollary 5.11).

*Why true.* (a) is `Lem_tdrrm` (a): a diagonal subsequence over a countable dense set of limit
points, with the uniform 1-Lipschitz bound of `r_Rm` along the rows (`Lem_tdrrm` (e)); the
existence of converging row sequences is Bamler II, Section 6 (for full-support limits,
`Correspondence.exists_pointConvergesWithin_of_compact_kernel_convergence`). (b) is `Lem_tdrrm`
(b). -/
def NashSubseqRadiusStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ, ∃ R : (P none).flow.SpaceTime → ℝ≥0∞,
      IsNashRowRadius (P := fun o => P (o.map ψ)) (C.reindex (Option.map ψ)) W
        (fun k => ρ (ψ k)) R ∧
      ∀ z : (P none).flow.SpaceTime, (∃ s ∈ (P none).times, (z.time : ℝ) < s) →
        z ∉ smoothSet (C.reindex (Option.map ψ)) W (hS.comp_strictMono hψ).ordConnected_times
          (fun o => hIn (o.map ψ)) (hS.comp_strictMono hψ).regularPartsCompatible' →
        R z = 0

variable (E) in
/-- **Child 2: the zero set of the curvature scale is null at almost every earlier time**
(Bamler III `Thm_SS_dimension_bound_limit` (b), l.4996, at `Δ = 1`, in the general setting;
the general-setting form of `Thm1528NullSliceAEStatement`). For a setting with restriction-branch
rows of bounded pole times and a curvature scale `R` of it (`IsNashRowRadius`), for every limit
point `z` and almost every earlier time `s`, `ν_{z;s}({R = 0}_s) = 0`.

*Why true.* Proposition 15.26 (`Prop_cover_sublevel_tdrrm`) at `Δ = 1`
(`canonicalSplittingRegularity_one`) covers `{R ≤ r} ∩ P*(x; A, -T)` by `C r^{-n-1-ε}` sets
`P*(q; r)`, with the noncollapsing at the row points from the pole bound and the bounded pole
times (Bamler I, Corollary 5.11); integrating over time with the pole mass bound
`Lem_nu_Pstar_bound` (l.4668) gives `∫ ν_{z;s}({R = 0}_s) ds ≤ C r^{1-ε} → 0`. -/
def NashRowRadiusNullAeStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ R : (P none).flow.SpaceTime → ℝ≥0∞, IsNashRowRadius C W ρ R →
    ∀ z : (P none).flow.SpaceTime,
      ∀ᵐ s : ℝ, ∀ hs : s ∈ (P none).times, ∀ hlt : s < (z.time : ℝ),
        (P none).flow.kernel ⟨s, hs⟩ z.time (show s ≤ (z.time : ℝ) from hlt.le) z.point
          {y | R (⟨⟨s, hs⟩, y⟩ : (P none).flow.SpaceTime) = 0} = 0

/-- **The subsequence null child over the two children.** Child 1 gives `ψ` and `R` with
`𝒮*(ψ) ⊆ {R = 0}` below the top; child 2, applied to the setting reindexed along `ψ`, makes
`{R = 0}_s` null for `ν_{z;s}` at almost every `s < 𝔱(z)`, and so is `𝒮*_s(ψ)`. -/
theorem nashSmallScaleNullAeSubseq'_of_children (h1 : NashSubseqRadiusStatement'.{u} E)
    (h2 : NashRowRadiusNullAeStatement'.{u} E) :
    NashSmallScaleNullAeSubseqStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z
  obtain ⟨T, hT⟩ := hTop
  obtain ⟨ψ, hψ, R, hR, hzero⟩ := h1 P C W hS hIn τ₀ Y₀ hτ₀ ρ ⟨T, hT⟩
  have hnull := h2 (fun o => P (o.map ψ)) (C.reindex (Option.map ψ)) W
    (hS.comp_strictMono hψ) τ₀ Y₀ hτ₀ (fun k => ρ (ψ k)) ⟨T, fun k => hT (ψ k)⟩ R hR z
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hnull] with s hs hsT hlt
  refine measure_mono_null (fun y hy => ?_) (hs hsT hlt)
  exact hzero _ ⟨z.time, z.time.2, hlt⟩ hy

/-- **The primed Nash transfer core over the two children**, through
`nashTransferCore'_of_subseq`. -/
theorem nashTransferCore'_of_radiusChildren (h1 : NashSubseqRadiusStatement'.{u} E)
    (h2 : NashRowRadiusNullAeStatement'.{u} E) : NashTransferCoreStatement'.{u} E :=
  nashTransferCore'_of_subseq (nashSmallScaleNullAeSubseq'_of_children h1 h2)

end RicciFlow.Bamler.Structure
