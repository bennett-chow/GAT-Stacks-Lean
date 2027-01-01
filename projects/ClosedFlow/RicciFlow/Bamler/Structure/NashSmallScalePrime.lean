/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSmallScale
import RicciFlow.Bamler.Structure.NashSupportRowPrime

/-! # Small entropy at small good scales at regular points, primed rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (c) (l.5256,
proof l.5306–5323) with Theorem `Thm_SS_dimension_bound_limit` (b) (l.4996) and the remark after
`Thm_NN_in_limit` (l.5261: `eq_dnu_SS_0_condition` holds for almost every `r`), along the given
sequence by Corollary `Cor_RRstar_RR` (l.5264).

The primed form of `NashSmallScale.lean`, for restriction-branch rows `NashSupportRow'` with
bounded pole times (`NashSupportRowPrime.lean`).

* `NashSmallScaleNullAeStatement' E` (**child**, `Thm_SS_dimension_bound_limit` (b)).
* `NashSmallScaleLowerBoundStatement' E` (**child**, `Thm_NN_in_limit` (c), lower half).
* `nashTransferSmallScale'_of_children`: the frozen `NashTransferSmallScaleStatement' E` over
  them, by `exists_small_scale_of_ae` (proved, `NashSmallScale.lean`).
* `nashSmallScaleNullAe_prime_of_old`, `nashSmallScaleLowerBound_prime_of_old`: each old child
  implies its primed form, so the primed children are no stronger than the old ones.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Child: the null condition at almost every earlier time, primed rows** (Bamler III
`Thm_SS_dimension_bound_limit` (b), l.4996, proof l.5017 from (a), l.4991–4995, and
`Lem_nu_Pstar_bound`, l.4668; the remark after `Thm_NN_in_limit`, l.5261; along the given
sequence by `Cor_RRstar_RR`, l.5264). In the core's setting with restriction-branch rows of
bounded pole times, for every limit point `z` and almost every earlier limit time `s < 𝔱(z)`,
`ν_{z;s}(𝒮*_s) = 0`, where `𝒮*` is the complement of `R* = smoothSet`.

*Why true.* `𝒮*_s` has measure zero in the sense of Bamler II, Definition 3.19, for almost all
`s` when `Δ ≥ 1` (here `Δ = 4`, `Cor_working_ass_holds`, l.5997); measure zero means exactly
`ν_{x;s}(𝒮*_s) = 0` for every later point `x`. It is implied by the old child
(`nashSmallScaleNullAe_prime_of_old`). -/
def NashSmallScaleNullAeStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ z : (P none).flow.SpaceTime,
      ∀ᵐ s : ℝ, ∀ hs : s ∈ (P none).times, ∀ hlt : s < (z.time : ℝ),
        (P none).flow.kernel ⟨s, hs⟩ z.time (show s ≤ (z.time : ℝ) from hlt.le) z.point
          {y | (⟨⟨s, hs⟩, y⟩ : (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0

/-- **Child: the Nash entropy at a regular point is almost nonnegative at small good scales,
primed rows** (Bamler III `Thm_NN_in_limit` (c), l.5256, proof l.5306–5323; along the given
sequence by `Cor_RRstar_RR`, l.5264). In the core's setting with restriction-branch rows of
bounded pole times, at a regular limit point `z` below a later limit time, for every `ε > 0`
there is `δ > 0` such that every scale `r ∈ (0, δ)` with `t(z) - r²` a limit time and
`ν_{z; t(z) - r²}(𝒮*) = 0` (eq. `eq_dnu_SS_0_condition`, l.5250) has `𝒩_z(r²) ≥ -ε`.

*Why true.* The source proof by contradiction: along good scales `r_j → 0` with
`𝒩_z(r_j²) ≤ -ε`, the bound `f_z ≥ -C*` (eq. `eq_f_geq_m_C_star`, from `eq_fxpinfty_bounds`),
the local concentration of `ν_{z;·}` and a blow-up at the regular point `z` give a solution of
the backward heat equation on `ℝⁿ × ℝ_-` with unit mass, `v ≤ C/|t|` and variance `≤ H_n |t|`,
hence the Gaussian, whose entropy is `0`, a contradiction. It is implied by the old child
(`nashSmallScaleLowerBound_prime_of_old`). -/
def NashSmallScaleLowerBoundStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ z : (P none).flow.SpaceTime, z ∈ (P none).flow.regularPart →
      (∃ s ∈ I none, (z.time : ℝ) < s) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
        ∀ hbase : (z.time : ℝ) - r ^ 2 ∈ (P none).times,
        (P none).flow.kernel ⟨_, hbase⟩ z.time
            (show (z.time : ℝ) - r ^ 2 ≤ z.time from sub_le_self _ (sq_nonneg r)) z.point
            {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
              smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
        -ε ≤ limitPointedNash (P none).flow (Module.finrank ℝ E) z (r ^ 2)

variable {E}

/-- The old null child implies the primed one. -/
theorem nashSmallScaleNullAe_prime_of_old (h : NashSmallScaleNullAeStatement.{u} E) :
    NashSmallScaleNullAeStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ _ z
  exact h P C W hS hIn τ₀ Y₀ hτ₀ (fun k => (ρ k).toNashSupportRow) z

/-- The old lower-bound child implies the primed one. -/
theorem nashSmallScaleLowerBound_prime_of_old (h : NashSmallScaleLowerBoundStatement.{u} E) :
    NashSmallScaleLowerBoundStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ _ z hz htop ε hε
  exact h P C W hS hIn τ₀ Y₀ hτ₀ (fun k => (ρ k).toNashSupportRow) z hz htop ε hε

/-- **Child (c) of the primed Nash transfer core, over its two primed children.** The
lower-bound child gives `δ`; the null condition at almost every earlier time and
`exists_small_scale_of_ae` give a good scale `r ∈ (0, δ)`. -/
theorem nashTransferSmallScale'_of_children
    (hnull : NashSmallScaleNullAeStatement'.{u} E)
    (hlow : NashSmallScaleLowerBoundStatement'.{u} E) :
    NashTransferSmallScaleStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hz htop ε hε
  obtain ⟨δ, hδ, hB⟩ := hlow P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hz htop ε hε
  have hT := hS.ordConnected_times none
  have hlow' : ∃ s ∈ (P none).times, s < (z.time : ℝ) := by
    obtain ⟨s, hs, hst⟩ := hS.leftOpen none _ ((P none).subset z.time.2)
    exact ⟨s, hS.fullyDefined none hs, hst⟩
  obtain ⟨r, hr, hrδ, hbase, hQ⟩ := exists_small_scale_of_ae hT z.time.2 hlow'
    (fun s hs => ∀ hlt : s < (z.time : ℝ),
      (P none).flow.kernel ⟨s, hs⟩ z.time (show s ≤ (z.time : ℝ) from hlt.le) z.point
        {y | (⟨⟨s, hs⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    ((hnull P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z).mono fun s h hs hlt _ => h hs hlt) hδ
  have h0 := hQ (sub_lt_self _ (pow_pos hr 2))
  exact ⟨r, hr, hbase, h0, hB r hr hrδ hbase h0⟩

end RicciFlow.Bamler.Structure
