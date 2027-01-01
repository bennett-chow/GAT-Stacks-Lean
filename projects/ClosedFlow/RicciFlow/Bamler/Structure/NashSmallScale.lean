/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashTransferCore

/-! # Small entropy at small good scales at regular points

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (c) (l.5256,
proof l.5306–5323) with Theorem `Thm_SS_dimension_bound_limit` (b) (l.4996) and the remark after
`Thm_NN_in_limit` (l.5261: `eq_dnu_SS_0_condition` holds for almost every `r`), along the given
sequence by Corollary `Cor_RRstar_RR` (l.5264). Everything concerns the given limit and the given
rows: no subsequence is taken.

* `exists_small_scale_of_ae` (**proved, setting-free**): if a property of the earlier times `s`
  of an interval holds for almost every `s < t`, and `t` is not the least time, then for every
  `δ > 0` there is a scale `r ∈ (0, δ)` with `t - r²` a time at which the property holds.
* `NashSmallScaleNullAeStatement E` (**child**, `Thm_SS_dimension_bound_limit` (b)).
* `NashSmallScaleLowerBoundStatement E` (**child**, `Thm_NN_in_limit` (c), lower half).
* `nashTransferSmallScale_of_children`: the frozen `NashTransferSmallScaleStatement` over them.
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

/-- **Good small scales from an almost-everywhere property of times.** Let `T` be an interval
containing `t` and some earlier time. If `Q s` holds for almost every `s < t` in `T`, then for
every `δ > 0` there is `r ∈ (0, δ)` with `t - r² ∈ T` and `Q (t - r²)`. -/
theorem exists_small_scale_of_ae {T : Set ℝ} (hT : T.OrdConnected) {t : ℝ} (ht : t ∈ T)
    (hlow : ∃ s ∈ T, s < t) (Q : ∀ s : ℝ, s ∈ T → Prop)
    (hQ : ∀ᵐ s : ℝ, ∀ hs : s ∈ T, s < t → Q s hs) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∃ hb : t - r ^ 2 ∈ T, Q (t - r ^ 2) hb := by
  obtain ⟨s₀, hs₀, hs₀t⟩ := hlow
  set a := max s₀ (t - δ ^ 2) with ha
  have hat : a < t := max_lt hs₀t (sub_lt_self _ (pow_pos hδ 2))
  have hne : volume.restrict (Ioo a t) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simpa using hat
  have : (ae (volume.restrict (Ioo a t))).NeBot := ae_neBot.2 hne
  obtain ⟨s, hsQ, hsI⟩ :=
    ((ae_restrict_of_ae hQ).and (ae_restrict_mem (measurableSet_Ioo (a := a) (b := t)))).exists
  have hsT : s ∈ T := hT.out hs₀ ht ⟨(le_max_left _ _).trans hsI.1.le, hsI.2.le⟩
  have hts : 0 < t - s := sub_pos.2 hsI.2
  refine ⟨Real.sqrt (t - s), Real.sqrt_pos.2 hts, ?_, ?_⟩
  · rw [Real.sqrt_lt' hδ]
    have := (le_max_right s₀ (t - δ ^ 2)).trans_lt hsI.1
    linarith
  · have key : ∀ s' : ℝ, s' = s → ∃ hb : s' ∈ T, Q s' hb := by
      rintro _ rfl
      exact ⟨hsT, hsQ hsT hsI.2⟩
    exact key _ (by rw [Real.sq_sqrt hts.le]; ring)

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Child: the null condition at almost every earlier time** (Bamler III
`Thm_SS_dimension_bound_limit` (b), l.4996, proof l.5017 from (a), l.4991–4995, and
`Lem_nu_Pstar_bound`, l.4668; the remark after `Thm_NN_in_limit`, l.5261; along the given
sequence by `Cor_RRstar_RR`, l.5264). In the core's setting, for every limit point `z` and almost
every earlier limit time `s < 𝔱(z)`, `ν_{z;s}(𝒮*_s) = 0`, where `𝒮*` is the complement of
`R* = smoothSet`.

*Why true.* `𝒮*_s` has measure zero in the sense of Bamler II, Definition 3.19, for almost all
`s` when `Δ ≥ 1` and for all `s` below the final time when `Δ ≥ 3` (here `Δ = 4`,
`Cor_working_ass_holds`, l.5997); measure zero means exactly `ν_{x;s}(𝒮*_s) = 0` for every later
point `x`. The a.e. form asked here is the weaker one. -/
def NashSmallScaleNullAeStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ (_ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k))),
    ∀ z : (P none).flow.SpaceTime,
      ∀ᵐ s : ℝ, ∀ hs : s ∈ (P none).times, ∀ hlt : s < (z.time : ℝ),
        (P none).flow.kernel ⟨s, hs⟩ z.time (show s ≤ (z.time : ℝ) from hlt.le) z.point
          {y | (⟨⟨s, hs⟩, y⟩ : (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0

/-- **Child: the Nash entropy at a regular point is almost nonnegative at small good scales**
(Bamler III `Thm_NN_in_limit` (c), l.5256, proof l.5306–5323; along the given sequence by
`Cor_RRstar_RR`, l.5264). In the core's setting, at a regular limit point `z` below a later
limit time, for every `ε > 0` there is `δ > 0` such that every scale `r ∈ (0, δ)` with
`t(z) - r²` a limit time and `ν_{z; t(z) - r²}(𝒮*) = 0` (eq. `eq_dnu_SS_0_condition`, l.5250)
has `𝒩_z(r²) ≥ -ε`. This is the `liminf ≥ 0` half of `lim 𝒩_z(r²) = 0` over such `r`.

*Why true.* This is the source proof by contradiction: along good scales `r_j → 0` with
`𝒩_z(r_j²) ≤ -ε`, the bound `f_z ≥ -C*` (eq. `eq_f_geq_m_C_star`, from `eq_fxpinfty_bounds`),
the local concentration of `ν_{z;·}` and a blow-up at the regular point `z` give a solution of
the backward heat equation on `ℝⁿ × ℝ_-` with unit mass, `v ≤ C/|t|` and variance `≤ H_n |t|`,
hence the Gaussian, whose entropy is `0`, a contradiction. -/
def NashSmallScaleLowerBoundStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ (_ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k))),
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

/-- **Child (c) of the Nash transfer core, over its two children.** The lower-bound child gives
`δ`; the null condition at almost every earlier time and `exists_small_scale_of_ae` give a good
scale `r ∈ (0, δ)`. -/
theorem nashTransferSmallScale_of_children
    (hnull : NashSmallScaleNullAeStatement.{u} E)
    (hlow : NashSmallScaleLowerBoundStatement.{u} E) :
    NashTransferSmallScaleStatement.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ z hz htop ε hε
  obtain ⟨δ, hδ, hB⟩ := hlow P C W hS hIn τ₀ Y₀ hτ₀ ρ z hz htop ε hε
  have hT := hS.ordConnected_times none
  have hlow' : ∃ s ∈ (P none).times, s < (z.time : ℝ) := by
    obtain ⟨s, hs, hst⟩ := hS.leftOpen none _ ((P none).subset z.time.2)
    exact ⟨s, hS.fullyDefined none hs, hst⟩
  obtain ⟨r, hr, hrδ, hbase, hQ⟩ := exists_small_scale_of_ae hT z.time.2 hlow'
    (fun s hs => ∀ hlt : s < (z.time : ℝ),
      (P none).flow.kernel ⟨s, hs⟩ z.time (show s ≤ (z.time : ℝ) from hlt.le) z.point
        {y | (⟨⟨s, hs⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    ((hnull P C W hS hIn τ₀ Y₀ hτ₀ ρ z).mono fun s h hs hlt _ => h hs hlt) hδ
  have h0 := hQ (sub_lt_self _ (pow_pos hr 2))
  exact ⟨r, hr, hbase, h0, hB r hr hrδ hbase h0⟩

end RicciFlow.Bamler.Structure
