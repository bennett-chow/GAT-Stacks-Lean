/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSmallScalePrime
import RicciFlow.Bamler.Structure.BoxThm24b

/-! # The null condition at almost every earlier time, primed rows, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_SS_dimension_bound_limit` (b)
(l.4996), proof l.5017: (b) follows from the cover (a) (l.4988–4995) and `Lem_nu_Pstar_bound`
(l.4668–4673). In the general setting of Bamler II, Section 9.4, with restriction-branch rows
`NashSupportRow'` of bounded pole times.

* `NashRowPoleMassStatement' E` (**child**, `Lem_nu_Pstar_bound` for the limit pole flow `μ_∞`
  at every limit time below a later limit time);
* `NashRowStarCoverStatement' E` (**child**, Theorem 15.28(a) for `𝒮* = 𝒳 ∖ ℛ*` of the GIVEN
  sequence, `Δ = 3`, at every limit time below a later limit time);
* `nashSmallScaleNullAe'_of_children`: `NashSmallScaleNullAeStatement' E` over them, through the
  set-generic core `isMeasureZeroSubset_of_setCovers` (`BoxThm24b.lean`). The conclusion holds at
  EVERY earlier time `s < 𝔱(z)`, hence almost everywhere.

The children are the general-setting forms of `NoncollapsedRFLimitPoleMassStatement`
(`BoxThm24b.lean`) and `NoncollapsedRFLimitStarCoverStatement` (`Box210NullEvery.lean`), whose
`box210NullEvery_of_children` is the same glue in the Subsection 2.3 setting.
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

/-- **Child: `Lem_nu_Pstar_bound` (l.4668–4673) for the limit pole flow, primed rows.** In the
setting of `NashSmallScaleNullAeStatement'`, at every limit time `t` below a later limit time,
for every earlier time `a` and margin `σ > 0` one constant `C` bounds the `μ_{∞,t}`-mass of the
slice at `t` of every `P*(q; r)` with `t(q) ≥ a + σ`, `r² ≤ σ / 4`, by `C r^n`,
`n = dim E`.

*Why true.* `μ_∞` is the limit of the pole kernels `ν_{p_k, top_k}` (`Setting.converges`).
By the compact convergence `I^k ⊇ [t, t']` eventually for a later limit time `t' > t`, so
`top_k - t ≥ (t' - t) / 2` eventually and `top_k - t ≤ T - t` by the pole time bound. The
noncollapsing `𝒩_{p_k}(τ₀) ≥ -Y₀` and the two-scale bound (Bamler I, Corollary 5.11) bound
`𝒩_{p_k}(top_k - t)` below, so the heat kernel upper bound (Bamler I, Theorem 7.1) bounds the
density of `ν_{p_k, top_k; t}` by `C (t' - t)^{-n/2}`; the upper volume bound for `P*(q; r)`
(Bamler I, `HKPstarVolBound`, using `R ≥ -n / (2σ')` on the row windows) gives `C r^n`, and
the bound passes to the limit (`Lem_limit_HK_bound`, `Lem_conv_P_star`). If
`t ∉ [t(q) - r², t(q) + r²]` the slice is empty. At the final time the bound fails (`μ_∞` may be
a Dirac mass), hence the later time. -/
def NashRowPoleMassStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (_ : Setting P C W (bamlerHn (Module.finrank ℝ E))),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ t : (P none).times, (∃ t' ∈ (P none).times, (t : ℝ) < t') →
      PoleParabolicMassBoundAt (P none).flow (P none).conjugate (Module.finrank ℝ E) t

/-- **Child: Theorem 15.28(a) for `𝒮*` of the GIVEN sequence, `Δ = 3`, primed rows**
(`Thm_SS_dimension_bound_limit` (a), l.4988–4995, with `Prop_cover_sublevel_tdrrm`,
l.4931–4935). In the setting of `NashSmallScaleNullAeStatement'`, at every limit time `t` below
a later limit time, the slice at `t` of `𝒮* = 𝒳 ∖ smoothSet C W` is covered by countably many
pieces, and the part of `𝒮*` in each piece by at most `C₀ r^{-n+1-η}` neighbourhoods `P*(q; r)`
centred in `𝒮*`, `0 < η < 1`, `n = dim E`.

*Why true.* The argument of `NoncollapsedRFLimitStarCoverStatement` (`Box210NullEvery.lean`),
which avoids the subsequence of `Lem_tdrrm` through the original-sequence radius
`r_*(x) = inf_{xᵢ → x within C} liminf r_Rm(xᵢ)`: (i) `𝒮* ⊆ {r_* = 0}` by the chart realization
of Claim 15.17(a) / Bamler II, Theorem 9.31 along the whole sequence; (ii) Prop 15.26 for
`{r_* ≤ r} ∩ P*(x_max; A, -T)`, since off the quantitative stratum (Prop 15.24, intrinsic to the
limit) the nearby row points are strongly split for large `i` and Assumption 15.6
(`Cor_working_ass_holds`, l.5997, `Δ = 4`, from the noncollapsing of the rows) with Prop 15.12
gives `r_Rm ≥ c σ`. `Δ = 4` implies `Δ = 3` for `r ≤ 1`. The pieces `P*(x_max; A, -T)` lie above
`-T`, a limit time (the times are left-open). -/
def NashRowStarCoverStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ t : (P none).times, (∃ t' ∈ (P none).times, (t : ℝ) < t') →
      SetSliceCoverAt (P none).flow
        {z : (P none).flow.SpaceTime |
          z ∉ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'}
        (Module.finrank ℝ E) 3 t

variable {E}

/-- **`Thm_SS_dimension_bound_limit` (b), primed rows, over its two children** (l.5017). At every
earlier time `s < 𝔱(z)` the pole mass bound and the cover of `𝒮*_s` give
`μ_{∞,s}(𝒮*_s) = 0`, hence `ν_{z;s}(𝒮*_s) = 0` (journal Definition 3.19); in particular for
almost every `s`. -/
theorem nashSmallScaleNullAe'_of_children (hmass : NashRowPoleMassStatement'.{u} E)
    (hcover : NashRowStarCoverStatement'.{u} E) : NashSmallScaleNullAeStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z
  refine Eventually.of_forall fun s hs hlt => ?_
  have hlater : ∃ t' ∈ (P none).times, ((⟨s, hs⟩ : (P none).times) : ℝ) < t' :=
    ⟨z.time, z.time.2, hlt⟩
  exact isMeasureZeroSubset_of_setCovers (P none).flow (P none).conjugate
    (hS.ordConnected_times none) _ ⟨s, hs⟩
    (hmass P C W hS τ₀ Y₀ hτ₀ ρ hTop ⟨s, hs⟩ hlater)
    (hcover P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop ⟨s, hs⟩ hlater) z.time hlt z.point

end RicciFlow.Bamler.Structure
